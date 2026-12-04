//! The Cairo corelib that matches the embedded compiler.
//!
//! The compiler crates are linked into hyperdrive, but the corelib is Cairo
//! source, so it is fetched once (sha256-pinned) into
//! `~/.hyperdrive/cairo-<version>/corelib`.

use std::fs;
use std::io::Read;
use std::path::PathBuf;

use anyhow::{Context, Result, bail};
use sha2::{Digest, Sha256};

pub const CAIRO_VERSION: &str = "2.22.0";
const TARBALL: &str = "https://codeload.github.com/starkware-libs/cairo/tar.gz/refs/tags/v2.22.0";
const TARBALL_SHA256: &str = "0654131f07c77329e1664d853852f95b4e7c0d5795149e34135a78c8bd77699d";

pub fn corelib_dir() -> Result<PathBuf> {
    Ok(hd_solc::home()?.join(format!("cairo-{CAIRO_VERSION}")).join("corelib"))
}

pub fn find_corelib() -> Result<Option<PathBuf>> {
    let dir = corelib_dir()?;
    Ok(dir.join("src").join("lib.cairo").exists().then_some(dir))
}

/// Locate the corelib, downloading it if needed.
pub fn ensure_corelib(progress: hd_solc::Progress) -> Result<PathBuf> {
    if let Some(dir) = find_corelib()? {
        return Ok(dir);
    }
    let resp = ureq::get(TARBALL).header("User-Agent", "hyperdrive").call().context("downloading Cairo corelib")?;
    let total = resp.headers().get("content-length").and_then(|v| v.to_str().ok()?.parse().ok());
    let mut reader = resp.into_body().into_reader();
    let mut body = Vec::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = reader.read(&mut buf)?;
        if n == 0 {
            break;
        }
        body.extend_from_slice(&buf[..n]);
        progress(body.len() as u64, total);
    }
    let actual = hex::encode(Sha256::digest(&body));
    if actual != TARBALL_SHA256 {
        bail!("Cairo {CAIRO_VERSION} source checksum mismatch: expected {TARBALL_SHA256}, got {actual}");
    }

    let dest = corelib_dir()?;
    let staging = dest.with_extension("partial");
    let _ = fs::remove_dir_all(&staging);
    fs::create_dir_all(&staging)?;
    let prefix = format!("cairo-{CAIRO_VERSION}/corelib/");
    let mut archive = tar::Archive::new(flate2::read::GzDecoder::new(&body[..]));
    for entry in archive.entries()? {
        let mut entry = entry?;
        let path = entry.path()?.to_string_lossy().to_string();
        let Some(rel) = path.strip_prefix(&prefix) else { continue };
        if rel.is_empty() || rel.contains("..") {
            continue;
        }
        let out = staging.join(rel);
        if entry.header().entry_type().is_dir() {
            fs::create_dir_all(&out)?;
        } else if entry.header().entry_type().is_file() {
            fs::create_dir_all(out.parent().unwrap())?;
            entry.unpack(&out)?;
        }
    }
    let _ = fs::remove_dir_all(&dest);
    fs::rename(&staging, &dest)?;
    Ok(dest)
}
