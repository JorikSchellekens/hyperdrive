//! `hyperdrive cache`: where the build cache is, how big, and emptying it.

use anyhow::Result;
use hd_cairo::cache;

use crate::ui;

fn mb(b: u64) -> String {
    format!("{:.1} MB", b as f64 / (1024.0 * 1024.0))
}

pub fn run(clean: bool) -> Result<()> {
    if clean {
        let (n, b) = cache::clean()?;
        ui::ok(&format!("removed {n} cache entries ({})", mb(b)));
        return Ok(());
    }
    let s = cache::stats()?;
    ui::header("Build cache");
    ui::row("location", &ui::tilde(&s.dir), "");
    ui::row("entries", &s.entries.to_string(), "");
    ui::row("size", &mb(s.bytes), &format!("cap {} (HD_CACHE_MAX_MB), least recently used evicted first", mb(s.cap)));
    ui::row("enabled", if cache::enabled() { "yes" } else { "no" }, "HD_NO_CACHE=1 disables it");
    ui::hint("`hyperdrive cache --clean` empties it");
    Ok(())
}
