//! Wall time per pipeline phase, printed with `--timings` (or
//! `HD_TIMINGS=1`), so slow steps are measured rather than guessed.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

static ENABLED: AtomicBool = AtomicBool::new(false);
static PHASES: Mutex<Vec<(String, Duration)>> = Mutex::new(Vec::new());

pub fn enable() {
    ENABLED.store(true, Ordering::Relaxed);
}

pub fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed) || std::env::var_os("HD_TIMINGS").is_some_and(|v| v != "0")
}

/// Run `f`, recording its wall time under `label`.
pub fn time<T>(label: &str, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let r = f();
    record(label, t.elapsed());
    r
}

pub fn record(label: &str, d: Duration) {
    if let Ok(mut p) = PHASES.lock() {
        p.push((label.to_string(), d));
    }
}

/// Print the recorded phases (summed per label, in first-seen order).
pub fn report() {
    if !enabled() {
        return;
    }
    let Ok(p) = PHASES.lock() else { return };
    let mut rows: Vec<(String, Duration, usize)> = Vec::new();
    for (l, d) in p.iter() {
        match rows.iter_mut().find(|(n, _, _)| n == l) {
            Some(r) => {
                r.1 += *d;
                r.2 += 1;
            }
            None => rows.push((l.clone(), *d, 1)),
        }
    }
    eprintln!("\ntimings (wall clock; phases may overlap when run in parallel):");
    for (l, d, n) in rows {
        let times = if n > 1 { format!("  ({n}x)") } else { String::new() };
        eprintln!("  {l:<34} {:>8.2}s{times}", d.as_secs_f64());
    }
}
