// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Hyper-V OpenHCL boot tests that periodically sample OpenHCL state.
//!
//! These match the plain boot and reboot tests, but log VP registers, VP exit
//! counters, VTL2 hrtimer state, and (for PCAT) enlightened INT13 disk
//! commands every few seconds. When the guest stops making progress, the PCAT
//! variants also log VTL0 low memory as seen by OpenHCL so that a hung boot
//! loader can be compared with its file on disk.

use anyhow::Context;
use futures::future::Either;
use inspect::Node;
use pal_async::DefaultDriver;
use pal_async::timer::PolledTimer;
use petri::PetriVmBuilder;
use petri::PetriVmRuntime;
use petri::PetriVmmBackend;
use petri::openhcl_diag::OpenHclDiagHandler;
use std::time::Duration;
use std::time::Instant;
use vmm_test_macros::vmm_test;

const SAMPLE_INTERVAL: Duration = Duration::from_secs(5);
const INSPECT_TIMEOUT: Duration = Duration::from_secs(10);
const STALLED_SAMPLES: u32 = 3;
/// A queued hrtimer this far past its expiry means the clock event device
/// was not programmed for it.
const OVERDUE_NS: i64 = 20_000_000;

fn lookup<'a>(node: &'a Node, path: &str) -> Option<&'a Node> {
    path.split('/').try_fold(node, |node, name| match node {
        Node::Dir(entries) => entries.iter().find(|e| e.name == name).map(|e| &e.node),
        _ => None,
    })
}

fn value(node: &Node, path: &str) -> String {
    match lookup(node, path) {
        Some(Node::Value(value)) => value.to_string(),
        Some(_) => "?".into(),
        None => "-".into(),
    }
}

fn vp_summary(vps: &Node, vp: &str) -> String {
    let reg = |name: &str| value(vps, &format!("{vp}/vtl0/registers/{name}"));
    let stat = |name: &str| value(vps, &format!("{vp}/backing/stats/{name}"));
    format!(
        "vp{vp}: state={} mp={} rip={} cs={}/{} cr0={} cr3={} cr4={} efer={} rflags={} \
         io_port={} mmio={} msr={} cpuid={} halt={} int_deliverable={} hypercall={} \
         exception={} vtl_transitions={} spurious={} kernel_returns={}",
        value(vps, &format!("{vp}/state")),
        value(vps, &format!("{vp}/vtl0/activity/mp_state")),
        reg("rip"),
        reg("cs/selector"),
        reg("cs/base"),
        reg("cr0"),
        reg("cr3"),
        reg("cr4"),
        reg("efer"),
        reg("rflags"),
        stat("io_port"),
        stat("mmio"),
        stat("msr"),
        stat("cpuid"),
        stat("halt"),
        stat("interrupt_deliverable"),
        stat("hypercall"),
        stat("exception_intercept"),
        value(vps, &format!("{vp}/stats/vtl_transitions")),
        value(vps, &format!("{vp}/stats/spurious_exits")),
        value(vps, &format!("{vp}/kernel_returns")),
    )
}

#[derive(Default)]
struct CpuTimers {
    expires_next: String,
    next_event: String,
    nr_events: String,
    nr_hangs: String,
    /// The most overdue queued hrtimer, from the "[in A to B nsecs]" field.
    min_in_ns: Option<i64>,
    overdue: u32,
}

/// Summarizes `/proc/timer_list` per CPU.
fn summarize_timer_list(text: &str) -> (String, bool) {
    let mut now = String::new();
    let mut cpus: Vec<CpuTimers> = Vec::new();
    let mut cpu: Option<usize> = None;
    let mut device_cpu: Option<usize> = None;
    let field = |line: &str| line.split(':').nth(1).unwrap_or("").trim().to_string();
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("now at ") {
            now = rest.trim_end_matches(" nsecs").to_string();
        } else if let Some(n) = trimmed.strip_prefix("cpu: ") {
            cpu = n.trim().parse().ok();
            device_cpu = None;
            if let Some(n) = cpu {
                if cpus.len() <= n {
                    cpus.resize_with(n + 1, Default::default);
                }
            }
        } else if let Some(n) = trimmed.strip_prefix("Per CPU device: ") {
            device_cpu = n.trim().parse().ok();
            cpu = None;
        } else if trimmed.starts_with("Broadcast device") || trimmed.starts_with("Tick Device") {
            if trimmed.starts_with("Broadcast device") {
                device_cpu = None;
            }
            cpu = None;
        } else if let Some(n) = device_cpu {
            if trimmed.starts_with("next_event:") {
                if let Some(c) = cpus.get_mut(n) {
                    c.next_event = field(trimmed).trim_end_matches(" nsecs").to_string();
                }
            }
        } else if let Some(c) = cpu.and_then(|n| cpus.get_mut(n)) {
            if trimmed.starts_with(".expires_next") {
                c.expires_next = field(trimmed).trim_end_matches(" nsecs").to_string();
            } else if trimmed.starts_with(".nr_events") {
                c.nr_events = field(trimmed);
            } else if trimmed.starts_with(".nr_hangs") {
                c.nr_hangs = field(trimmed);
            } else if let Some(pos) = trimmed.find("[in ") {
                // "[in A to B nsecs]": B is the latest acceptable expiry.
                let latest = trimmed[pos + 4..]
                    .split(" to ")
                    .nth(1)
                    .and_then(|s| s.split(' ').next())
                    .and_then(|s| s.parse::<i64>().ok());
                if let Some(latest) = latest {
                    c.min_in_ns = Some(c.min_in_ns.map_or(latest, |m| m.min(latest)));
                    if latest < -OVERDUE_NS {
                        c.overdue += 1;
                    }
                }
            }
        }
    }
    let mut out = format!("now={now}");
    let mut overdue = false;
    for (n, c) in cpus.iter().enumerate() {
        overdue |= c.overdue != 0;
        out.push_str(&format!(
            " | cpu{n}: expires_next={} next_event={} events={} hangs={} min_in_ns={} overdue={}",
            c.expires_next,
            c.next_event,
            c.nr_events,
            c.nr_hangs,
            c.min_in_ns.map_or("-".to_string(), |v| v.to_string()),
            c.overdue,
        ));
    }
    (out, overdue)
}

/// Previous VTL2 CPU accounting, for computing per-sample deltas.
#[derive(Default)]
struct CpuSampler {
    cpus: std::collections::HashMap<String, Vec<u64>>,
    threads: std::collections::HashMap<String, u64>,
}

/// Logs how VTL2 CPUs spent the last sample interval and which VTL2 threads
/// used them. VTL0 runs from the VTL2 idle loop in the default reentry mode,
/// so a busy VTL2 CPU delays its VTL0 VP.
async fn sample_vtl2_cpu(
    diag: &OpenHclDiagHandler,
    phase: &str,
    elapsed: u64,
    state: &mut CpuSampler,
) {
    let script = "cat /proc/stat; echo ===; for t in /proc/[0-9]*/task/[0-9]*; do \
                  cat $t/stat 2>/dev/null; echo; done";
    let output = match diag.run_vtl2_command("sh", ["-c", script]).await {
        Ok(result) => result.stdout,
        Err(err) => {
            tracing::warn!(
                phase,
                elapsed,
                error = err.as_ref() as &dyn std::error::Error,
                "PCAT_TRACE: reading VTL2 CPU accounting failed"
            );
            return;
        }
    };
    let (stat, tasks) = output.split_once("===").unwrap_or((&output, ""));

    let mut cpus = Vec::new();
    for line in stat.lines().filter(|l| l.starts_with("cpu")) {
        let mut fields = line.split_whitespace();
        let Some(name) = fields.next() else { continue };
        let values: Vec<u64> = fields.filter_map(|v| v.parse().ok()).collect();
        if values.len() < 7 {
            continue;
        }
        if let Some(prev) = state.cpus.get(name) {
            let delta: Vec<u64> = values
                .iter()
                .zip(prev)
                .map(|(v, p)| v.saturating_sub(*p))
                .collect();
            // user nice system idle iowait irq softirq [steal ...]
            cpus.push(format!(
                "{name}: user={} sys={} idle={} irq={} softirq={}",
                delta[0] + delta[1],
                delta[2],
                delta[3] + delta[4],
                delta[5],
                delta[6]
            ));
        }
        state.cpus.insert(name.to_string(), values);
    }

    let mut per_cpu: std::collections::BTreeMap<u32, Vec<(u64, String)>> = Default::default();
    for line in tasks.lines() {
        let Some((head, rest)) = line.rsplit_once(')') else {
            continue;
        };
        let Some((tid, comm)) = head.split_once(" (") else {
            continue;
        };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        // Fields after the command: state is 0, utime 11, stime 12, processor 36.
        let (Some(utime), Some(stime), Some(cpu)) = (
            fields.get(11).and_then(|v| v.parse::<u64>().ok()),
            fields.get(12).and_then(|v| v.parse::<u64>().ok()),
            fields.get(36).and_then(|v| v.parse::<u32>().ok()),
        ) else {
            continue;
        };
        let total = utime + stime;
        let prev = state.threads.insert(tid.to_string(), total);
        let delta = total.saturating_sub(prev.unwrap_or(total));
        if delta > 0 {
            per_cpu
                .entry(cpu)
                .or_default()
                .push((delta, format!("{comm}({tid})={delta}")));
        }
    }
    let mut busiest = Vec::new();
    for (cpu, mut threads) in per_cpu {
        threads.sort_by_key(|t| std::cmp::Reverse(t.0));
        let top: Vec<_> = threads.into_iter().take(4).map(|(_, s)| s).collect();
        busiest.push(format!("cpu{cpu}: {}", top.join(" ")));
    }
    tracing::info!(
        phase,
        elapsed,
        "PCAT_TRACE: vtl2 cpu ticks {} | threads {}",
        cpus.join(" | "),
        busiest.join(" | ")
    );
}

async fn sample_vtl2_timers(diag: &OpenHclDiagHandler, phase: &str, elapsed: u64) {
    match diag.run_vtl2_command("cat", ["/proc/timer_list"]).await {
        Ok(result) => {
            let (summary, overdue) = summarize_timer_list(&result.stdout);
            tracing::info!(phase, elapsed, overdue, "PCAT_TRACE: vtl2 timers {summary}");
            if overdue {
                tracing::warn!(
                    phase,
                    elapsed,
                    "PCAT_TRACE: overdue VTL2 hrtimer; full timer_list:\n{}",
                    result.stdout
                );
            }
        }
        Err(err) => tracing::warn!(
            phase,
            elapsed,
            error = err.as_ref() as &dyn std::error::Error,
            "PCAT_TRACE: reading VTL2 timer_list failed"
        ),
    }
}

/// Samples OpenHCL state until dropped.
async fn sample(driver: &DefaultDriver, diag: &OpenHclDiagHandler, phase: &str, pcat: bool) {
    let start = Instant::now();
    let mut timer = PolledTimer::new(driver);
    let mut last_seq: Option<u64> = None;
    let mut last_progress = String::new();
    let mut stalled = 0;
    let mut dumped_memory = false;
    let mut cpu_sampler = CpuSampler::default();
    let mut logged_startup = false;
    let mut last_kernel_returns = 0;
    loop {
        let elapsed = start.elapsed().as_secs();
        let vps = match diag
            .inspect("vm/partition/vp", None, Some(INSPECT_TIMEOUT))
            .await
        {
            Ok(vps) => vps,
            Err(err) => {
                tracing::warn!(
                    phase,
                    elapsed,
                    error = err.as_ref() as &dyn std::error::Error,
                    "PCAT_TRACE: VP inspect failed"
                );
                timer.sleep(SAMPLE_INTERVAL).await;
                continue;
            }
        };
        let ide = if pcat {
            diag.inspect("vm/ide/primary/eint13_history", None, Some(INSPECT_TIMEOUT))
                .await
                .ok()
        } else {
            None
        };
        let total: u64 = ide
            .as_ref()
            .map_or(0, |ide| value(ide, "total").parse().unwrap_or(0));
        let enter_modes = diag
            .inspect("vm/partition/enter_modes", None, Some(INSPECT_TIMEOUT))
            .await
            .map_or_else(
                |_| "-".to_string(),
                |node| format!("{}/{}", value(&node, "first"), value(&node, "second")),
            );
        tracing::info!(
            phase,
            elapsed,
            enter_modes,
            "PCAT_TRACE: {} | {} | eint13 total={} errors={} ignored={} now_ms={}",
            vp_summary(&vps, "0"),
            vp_summary(&vps, "1"),
            total,
            ide.as_ref().map_or("-".into(), |ide| value(ide, "errors")),
            ide.as_ref().map_or("-".into(), |ide| value(ide, "ignored")),
            ide.as_ref().map_or("-".into(), |ide| value(ide, "now_ms")),
        );
        if let Some(Node::Dir(entries)) = &ide {
            for entry in entries {
                let Ok(seq) = entry.name.parse::<u64>() else {
                    continue;
                };
                if last_seq.is_some_and(|last| seq <= last) {
                    continue;
                }
                let record = &entry.node;
                tracing::info!(
                    phase,
                    "PCAT_TRACE: eint13 seq={seq} cmd={} lba={} blocks={} prd={} \
                     packet={} start_ms={} end_ms={} status={}",
                    value(record, "command"),
                    value(record, "lba"),
                    value(record, "block_count"),
                    value(record, "prd_table"),
                    value(record, "packet_gpa"),
                    value(record, "start_ms"),
                    value(record, "end_ms"),
                    value(record, "status"),
                );
            }
        }
        if total > 0 {
            last_seq = Some(total - 1);
        }

        sample_vtl2_timers(diag, phase, elapsed).await;
        sample_vtl2_cpu(diag, phase, elapsed, &mut cpu_sampler).await;

        // A new OpenHCL instance (after a guest reset) restarts its counters.
        let kernel_returns: u64 = value(&vps, "0/kernel_returns").parse().unwrap_or(0);
        if kernel_returns < last_kernel_returns {
            logged_startup = false;
        }
        last_kernel_returns = kernel_returns;
        if !logged_startup {
            logged_startup = true;
            for vp in ["0", "1"] {
                tracing::info!(
                    phase,
                    elapsed,
                    "PCAT_TRACE: vp{vp} startup runs total={} init={} first={} | first io={} | watched={}",
                    value(&vps, &format!("{vp}/backing/run_history/total")),
                    value(&vps, &format!("{vp}/backing/run_history/init_state")),
                    value(&vps, &format!("{vp}/backing/run_history/first")),
                    value(&vps, &format!("{vp}/backing/io_history/first")),
                    value(&vps, &format!("{vp}/backing/io_history/watched")),
                );
            }
        }
        tracing::info!(
            phase,
            elapsed,
            "PCAT_TRACE: vp0 io ports={} recent={}",
            value(&vps, "0/backing/io_history/port_counts"),
            value(&vps, "0/backing/io_history/recent"),
        );

        // A guest spinning on a device keeps its exit counters moving, so
        // treat "no new BIOS disk reads and not yet in long mode" as no
        // progress.
        let efer = u64::from_str_radix(
            value(&vps, "0/vtl0/registers/efer").trim_start_matches("0x"),
            16,
        )
        .unwrap_or(0);
        let progress = format!("{} {}", total, efer & 0x400);
        if progress == last_progress && efer & 0x400 == 0 {
            stalled += 1;
        } else {
            stalled = 0;
            last_progress = progress;
        }
        if pcat && stalled >= STALLED_SAMPLES && !dumped_memory {
            dumped_memory = true;
            match diag
                .inspect("vm/ide/vtl0_low_memory", None, Some(INSPECT_TIMEOUT))
                .await
            {
                Ok(memory) => tracing::info!(
                    phase,
                    elapsed,
                    "PCAT_TRACE: no BIOS disk progress; low memory pages={} stub={} bios={}",
                    value(&memory, "fnv1a64_4k_pages_0_to_1m"),
                    value(&memory, "bytes_0x20800_to_0x20900"),
                    value(&memory, "bytes_0xfef80_to_0xff080"),
                ),
                Err(err) => tracing::warn!(
                    phase,
                    error = err.as_ref() as &dyn std::error::Error,
                    "PCAT_TRACE: low memory inspect failed"
                ),
            }
            for vp in ["0", "1"] {
                tracing::info!(
                    phase,
                    elapsed,
                    "PCAT_TRACE: vp{vp} watched ports dropped={} {}",
                    value(&vps, &format!("{vp}/backing/io_history/watched_dropped")),
                    value(&vps, &format!("{vp}/backing/io_history/watched")),
                );
            }
            for path in [
                "vm/ide/vtl0_low_memory_dma",
                "vm/pit",
                "vm/piix4-rtc",
                "vm/pic",
                "vm/vmtime",
            ] {
                match diag.inspect(path, None, Some(INSPECT_TIMEOUT)).await {
                    Ok(node) => tracing::info!(phase, elapsed, "PCAT_TRACE: {path}: {node}"),
                    Err(err) => tracing::warn!(
                        phase,
                        error = err.as_ref() as &dyn std::error::Error,
                        "PCAT_TRACE: {path} inspect failed"
                    ),
                }
            }
        }
        timer.sleep(SAMPLE_INTERVAL).await;
    }
}

/// Runs `fut` while sampling OpenHCL state.
async fn traced<R>(
    driver: &DefaultDriver,
    diag: &OpenHclDiagHandler,
    phase: &str,
    pcat: bool,
    fut: impl Future<Output = anyhow::Result<R>>,
) -> anyhow::Result<R> {
    let sampler = std::pin::pin!(sample(driver, diag, phase, pcat));
    let fut = std::pin::pin!(fut);
    match futures::future::select(fut, sampler).await {
        Either::Left((result, _)) => result,
        Either::Right(((), _)) => unreachable!("sampler never completes"),
    }
}

async fn traced_boot<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    driver: &DefaultDriver,
    pcat: bool,
    reboots: usize,
) -> anyhow::Result<()> {
    let mut vm = config.run_without_agent().await?;
    let diag = vm.backend().openhcl_diag().context("no OpenHCL diag")?;
    let mut agent = traced(driver, &diag, "boot", pcat, vm.wait_for_agent()).await?;
    for n in 0..reboots {
        agent.ping().await?;
        agent.reboot().await?;
        let phase = format!("reboot{n}");
        agent = traced(driver, &diag, &phase, pcat, vm.wait_for_reset()).await?;
    }
    agent.ping().await?;
    agent.power_off().await?;
    vm.wait_for_clean_teardown().await?;
    Ok(())
}

/// Same as the `boot` test, while tracing VP, VTL2 timer, and disk progress.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn boot_pcat_trace<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(config, &driver, true, 0).await
}

/// Same as the `reboot` test, while tracing VP, VTL2 timer, and disk progress.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn reboot_pcat_trace<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(config, &driver, true, 1).await
}

/// OpenHCL command line that makes the kernel reenter VTL0 directly from the
/// VP thread instead of from the VTL2 idle loop.
const FAST_REENTRY_CMDLINE: &str = "OPENHCL_ENTER_MODE_SECOND=fast";

/// [`boot_pcat_trace`] with direct lower VTL reentry.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn boot_pcat_trace_fast_reentry<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(
        config.with_openhcl_command_line(FAST_REENTRY_CMDLINE),
        &driver,
        true,
        0,
    )
    .await
}

/// [`reboot_pcat_trace`] with direct lower VTL reentry.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn reboot_pcat_trace_fast_reentry<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(
        config.with_openhcl_command_line(FAST_REENTRY_CMDLINE),
        &driver,
        true,
        1,
    )
    .await
}

/// SNP Windows boot while tracing VP and VTL2 timer state.
#[vmm_test(hyperv_openhcl_uefi_x64[snp](vhd(windows_datacenter_core_2025_x64_prepped)))]
async fn boot_snp_trace<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(config, &driver, false, 0).await
}

/// SNP Windows boot and two reboots while tracing VP and VTL2 timer state.
#[vmm_test(hyperv_openhcl_uefi_x64[snp](vhd(windows_datacenter_core_2025_x64_prepped)))]
async fn reboot_snp_trace<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(config, &driver, false, 2).await
}

/// OpenHCL command line that keeps OpenHCL info and debug logs off the VTL2
/// serial console, so that the console printer thread does not compete with
/// the idle task that runs VTL0 in the default reentry mode.
const QUIET_CONSOLE_CMDLINE: &str = "loglevel=5";

/// [`boot_pcat_trace`] with OpenHCL info and debug logs kept off the console.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn boot_pcat_trace_quiet_console<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(
        config.with_openhcl_command_line(QUIET_CONSOLE_CMDLINE),
        &driver,
        true,
        0,
    )
    .await
}

/// [`reboot_pcat_trace`] with OpenHCL info and debug logs kept off the console.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn reboot_pcat_trace_quiet_console<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(
        config.with_openhcl_command_line(QUIET_CONSOLE_CMDLINE),
        &driver,
        true,
        1,
    )
    .await
}

/// [`reboot_snp_trace`] with direct lower VTL reentry.
#[vmm_test(hyperv_openhcl_uefi_x64[snp](vhd(windows_datacenter_core_2025_x64_prepped)))]
async fn reboot_snp_trace_fast_reentry<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    traced_boot(
        config.with_openhcl_command_line(FAST_REENTRY_CMDLINE),
        &driver,
        false,
        2,
    )
    .await
}

/// Number of reboots in the SNP crash comparison tests.
const SNP_COMPARISON_REBOOTS: usize = 3;

/// Boots and reboots like [`traced_boot`], but without sampling OpenHCL, so
/// that inspect requests cannot wake processors that would otherwise stay
/// stalled.
async fn untraced_boot<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    reboots: usize,
) -> anyhow::Result<()> {
    let (mut vm, mut agent) = config.run().await?;
    for _ in 0..reboots {
        agent.ping().await?;
        agent.reboot().await?;
        agent = vm.wait_for_reset().await?;
    }
    agent.ping().await?;
    agent.power_off().await?;
    vm.wait_for_clean_teardown().await?;
    Ok(())
}

macro_rules! snp_crash_comparison {
    ($($name:ident: $cmdline:expr, $traced:expr),* $(,)?) => {
        $(
            /// SNP Windows boot and repeated reboots, used to compare guest
            /// crash rates with and without OpenHCL sampling and between lower
            /// VTL reentry modes.
            #[vmm_test(hyperv_openhcl_uefi_x64[snp](vhd(windows_datacenter_core_2025_x64_prepped)))]
            async fn $name<T: PetriVmmBackend>(
                config: PetriVmBuilder<T>,
                _: (),
                driver: DefaultDriver,
            ) -> anyhow::Result<()> {
                let cmdline: Option<&str> = $cmdline;
                let config = match cmdline {
                    Some(cmdline) => config.with_openhcl_command_line(cmdline),
                    None => config,
                };
                if $traced {
                    traced_boot(config, &driver, false, SNP_COMPARISON_REBOOTS).await
                } else {
                    untraced_boot(config, SNP_COMPARISON_REBOOTS).await
                }
            }
        )*
    };
}

/// OpenHCL command line that makes every SNP lower VTL exit return to user
/// mode instead of being handled by the kernel.
const NO_KERNEL_EXIT_OFFLOAD_CMDLINE: &str = "OPENHCL_SNP_DISABLE_KERNEL_EXIT_OFFLOAD=1";

snp_crash_comparison! {
    snp_reboots_default_a: None, false,
    snp_reboots_default_b: None, false,
    snp_reboots_default_c: None, false,
    snp_reboots_default_d: None, false,
    snp_reboots_no_offload_a: Some(NO_KERNEL_EXIT_OFFLOAD_CMDLINE), false,
    snp_reboots_no_offload_b: Some(NO_KERNEL_EXIT_OFFLOAD_CMDLINE), false,
    snp_reboots_no_offload_c: Some(NO_KERNEL_EXIT_OFFLOAD_CMDLINE), false,
    snp_reboots_no_offload_d: Some(NO_KERNEL_EXIT_OFFLOAD_CMDLINE), false,
}
