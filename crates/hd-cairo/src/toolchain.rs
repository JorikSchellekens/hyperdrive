//! The Cairo corelib that matches the embedded compiler.
//!
//! The compiler crates are linked into hyperdrive, but the corelib is Cairo
//! source, so it is fetched once (sha256-pinned) into
//! `~/.hyperdrive/cairo-<version>/corelib`. OpenZeppelin Contracts for
//! Cairo (for the native baselines of `hyperdrive bench`) are fetched the
//! same way into `~/.hyperdrive/oz-cairo-<version>`.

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
    let dest = corelib_dir()?;
    let prefix = format!("cairo-{CAIRO_VERSION}/corelib/");
    fetch(TARBALL, TARBALL_SHA256, &format!("Cairo {CAIRO_VERSION} source"), progress, &dest, &|path| {
        path.strip_prefix(&prefix).map(str::to_string)
    })?;
    Ok(dest)
}

/// OpenZeppelin Contracts for Cairo, the source of the native baselines in
/// `hyperdrive bench`. Compiled with the embedded compiler like everything else.
pub const OZ_CAIRO_VERSION: &str = "4.0.1";
const OZ_TARBALL: &str = "https://codeload.github.com/OpenZeppelin/cairo-contracts/tar.gz/refs/tags/v4.0.1";
const OZ_TARBALL_SHA256: &str = "70110696e34651c494cd551fe706aad12a3d2b833490224c8edf33cca4155291";
/// The Cairo edition the OpenZeppelin packages are written in.
pub const OZ_CAIRO_EDITION: &str = "2024_07";

/// (crate name, package directory) of the OpenZeppelin packages the
/// baselines use, in dependency order.
pub const OZ_PACKAGES: &[(&str, &str)] = &[
    ("openzeppelin_interfaces", "interfaces"),
    ("openzeppelin_utils", "utils"),
    ("openzeppelin_introspection", "introspection"),
    ("openzeppelin_access", "access"),
    ("openzeppelin_account", "account"),
    ("openzeppelin_token", "token"),
    ("openzeppelin_governance", "governance"),
];

/// `~/.hyperdrive/oz-cairo-<version>`: one directory per package, each with its `src`.
pub fn oz_cairo_dir() -> Result<PathBuf> {
    Ok(hd_solc::home()?.join(format!("oz-cairo-{OZ_CAIRO_VERSION}")))
}

/// Locate OpenZeppelin Contracts for Cairo, downloading it (sha256-pinned) if needed.
pub fn ensure_oz_cairo(progress: hd_solc::Progress) -> Result<PathBuf> {
    let dest = oz_cairo_dir()?;
    if OZ_PACKAGES.iter().all(|(_, p)| dest.join(p).join("src").join("lib.cairo").exists()) {
        return Ok(dest);
    }
    let prefix = format!("cairo-contracts-{OZ_CAIRO_VERSION}/packages/");
    fetch(OZ_TARBALL, OZ_TARBALL_SHA256, &format!("OpenZeppelin Contracts for Cairo {OZ_CAIRO_VERSION}"), progress, &dest, &|path| {
        let rel = path.strip_prefix(&prefix)?;
        let (pkg, rest) = rel.split_once('/')?;
        (OZ_PACKAGES.iter().any(|(_, p)| *p == pkg) && rest.starts_with("src/")).then(|| rel.to_string())
    })?;
    Ok(dest)
}

/// Download a tarball, check its sha256, and unpack the entries `keep` maps
/// to a relative path into `dest` (replacing it).
fn fetch(url: &str, sha256: &str, what: &str, progress: hd_solc::Progress, dest: &std::path::Path, keep: &dyn Fn(&str) -> Option<String>) -> Result<()> {
    let resp = ureq::get(url).header("User-Agent", "hyperdrive").call().with_context(|| format!("downloading {what}"))?;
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
    if actual != sha256 {
        bail!("{what} checksum mismatch: expected {sha256}, got {actual}");
    }

    let staging = dest.with_extension("partial");
    let _ = fs::remove_dir_all(&staging);
    fs::create_dir_all(&staging)?;
    let mut archive = tar::Archive::new(flate2::read::GzDecoder::new(&body[..]));
    for entry in archive.entries()? {
        let mut entry = entry?;
        let path = entry.path()?.to_string_lossy().to_string();
        let Some(rel) = keep(&path) else { continue };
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
    let _ = fs::remove_dir_all(dest);
    fs::rename(&staging, dest)?;
    Ok(())
}
