// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Hyper-V PCAT boot tests that periodically sample OpenHCL inspect state.
//!
//! These match the plain boot and reboot tests, but log VP registers, VP exit
//! counters, and enlightened INT13 disk commands every few seconds. When the
//! guest stops making progress, they also log VTL0 low memory as seen by
//! OpenHCL so that a hung boot loader can be compared with its file on disk.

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
         exception={} vtl_transitions={} spurious={}",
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
    )
}

/// Samples OpenHCL state until dropped.
async fn sample(driver: &DefaultDriver, diag: &OpenHclDiagHandler, phase: &str) {
    let start = Instant::now();
    let mut timer = PolledTimer::new(driver);
    let mut last_seq: Option<u64> = None;
    let mut last_progress = String::new();
    let mut stalled = 0;
    let mut dumped_memory = false;
    loop {
        let elapsed = start.elapsed().as_secs();
        let vps = diag
            .inspect("vm/partition/vp", None, Some(INSPECT_TIMEOUT))
            .await;
        let ide = diag
            .inspect("vm/ide/primary/eint13_history", None, Some(INSPECT_TIMEOUT))
            .await;
        match (&vps, &ide) {
            (Ok(vps), Ok(ide)) => {
                let total: u64 = value(ide, "total").parse().unwrap_or(0);
                tracing::info!(
                    phase,
                    elapsed,
                    "PCAT_TRACE: {} | {} | eint13 total={} errors={} ignored={} now_ms={}",
                    vp_summary(vps, "0"),
                    vp_summary(vps, "1"),
                    total,
                    value(ide, "errors"),
                    value(ide, "ignored"),
                    value(ide, "now_ms"),
                );
                if let Node::Dir(entries) = ide {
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

                let progress = format!(
                    "{} {} {} {}",
                    value(vps, "0/vtl0/registers/rip"),
                    value(vps, "0/vtl0/registers/cs/base"),
                    value(vps, "0/backing/stats/io_port"),
                    total
                );
                if progress == last_progress {
                    stalled += 1;
                } else {
                    stalled = 0;
                    last_progress = progress;
                }
                if stalled >= STALLED_SAMPLES && !dumped_memory {
                    dumped_memory = true;
                    match diag
                        .inspect("vm/ide/vtl0_low_memory", None, Some(INSPECT_TIMEOUT))
                        .await
                    {
                        Ok(memory) => tracing::info!(
                            phase,
                            elapsed,
                            "PCAT_TRACE: no VP0 or disk progress; low memory pages={} stub={}",
                            value(&memory, "fnv1a64_4k_pages_0_to_1m"),
                            value(&memory, "bytes_0x20800_to_0x20900"),
                        ),
                        Err(err) => tracing::warn!(
                            phase,
                            error = err.as_ref() as &dyn std::error::Error,
                            "PCAT_TRACE: low memory inspect failed"
                        ),
                    }
                }
            }
            _ => {
                for err in [vps.as_ref().err(), ide.as_ref().err()]
                    .into_iter()
                    .flatten()
                {
                    tracing::warn!(
                        phase,
                        elapsed,
                        error = err.as_ref() as &dyn std::error::Error,
                        "PCAT_TRACE: inspect failed"
                    );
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
    fut: impl Future<Output = anyhow::Result<R>>,
) -> anyhow::Result<R> {
    let sampler = std::pin::pin!(sample(driver, diag, phase));
    let fut = std::pin::pin!(fut);
    match futures::future::select(fut, sampler).await {
        Either::Left((result, _)) => result,
        Either::Right(((), _)) => unreachable!("sampler never completes"),
    }
}

/// Same as the `boot` test, while tracing VP and disk progress.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn boot_pcat_trace<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    let mut vm = config.run_without_agent().await?;
    let diag = vm.backend().openhcl_diag().context("no OpenHCL diag")?;
    let agent = traced(&driver, &diag, "boot", vm.wait_for_agent()).await?;
    agent.power_off().await?;
    vm.wait_for_clean_teardown().await?;
    Ok(())
}

/// Same as the `reboot` test, while tracing VP and disk progress.
#[vmm_test(
    hyperv_openhcl_pcat_x64(vhd(windows_datacenter_core_2022_x64)),
    hyperv_openhcl_pcat_x64(vhd(ubuntu_2504_server_x64))
)]
async fn reboot_pcat_trace<T: PetriVmmBackend>(
    config: PetriVmBuilder<T>,
    _: (),
    driver: DefaultDriver,
) -> anyhow::Result<()> {
    let mut vm = config.run_without_agent().await?;
    let diag = vm.backend().openhcl_diag().context("no OpenHCL diag")?;
    let agent = traced(&driver, &diag, "boot", vm.wait_for_agent()).await?;
    agent.ping().await?;
    agent.reboot().await?;
    let agent = traced(&driver, &diag, "reboot", vm.wait_for_reset()).await?;
    agent.ping().await?;
    agent.power_off().await?;
    vm.wait_for_clean_teardown().await?;
    Ok(())
}
