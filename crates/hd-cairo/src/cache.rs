//! Content-addressed cache of compiled Cairo artifacts under
//! `~/.hyperdrive/cache` (or `HD_CACHE_DIR`).
//!
//! An entry's key is a SHA-256 over everything that determines the
//! compiler's output (see [`Key`]): the full text of every source file of
//! the project, the corelib's files, the Cairo version, the compile mode and
//! its options (the inlining strategy from `HD_INLINE`), and this crate's own
//! compile driver source. Nothing is keyed by path or timestamp, so a hit is
//! the output of compiling exactly these inputs; an entry is never updated
//! in place, only written whole (tmp file + rename) or evicted.
//!
//! The cache holds at most `HD_CACHE_MAX_MB` megabytes (default 1024);
//! least recently used entries go first. `HD_NO_CACHE=1` bypasses it.

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::SystemTime;

use anyhow::{Context, Result};
use sha2::{Digest, Sha256};

/// Bump when the format of any cached value changes.
const SCHEMA: &str = "hd-cache-1";

/// The compile driver: a change to how this crate calls the compiler
/// invalidates every entry.
const DRIVER: &str = include_str!("compile.rs");

pub fn dir() -> Result<PathBuf> {
    if let Some(d) = std::env::var_os("HD_CACHE_DIR") {
        return Ok(PathBuf::from(d));
    }
    Ok(hd_solc::home()?.join("cache"))
}

pub fn enabled() -> bool {
    std::env::var_os("HD_NO_CACHE").is_none_or(|v| v == "0")
}

fn max_bytes() -> u64 {
    std::env::var("HD_CACHE_MAX_MB").ok().and_then(|v| v.parse::<u64>().ok()).unwrap_or(1024) * 1024 * 1024
}

/// A cache key under construction: feed it every input of a compilation.
pub struct Key(Sha256);

impl Key {
    pub fn new(kind: &str) -> Key {
        let mut k = Key(Sha256::new());
        k.str(SCHEMA);
        k.str(env!("CARGO_PKG_VERSION"));
        k.str(crate::toolchain::CAIRO_VERSION);
        k.str(DRIVER);
        k.str(kind);
        k
    }

    /// Length-prefixed, so concatenations cannot collide.
    pub fn str(&mut self, s: &str) -> &mut Self {
        self.bytes(s.as_bytes())
    }

    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.0.update((b.len() as u64).to_le_bytes());
        self.0.update(b);
        self
    }

    /// Every `(path, contents)` pair, in a canonical order.
    pub fn files(&mut self, files: &[(String, String)]) -> &mut Self {
        let mut sorted: Vec<&(String, String)> = files.iter().collect();
        sorted.sort();
        self.str(&sorted.len().to_string());
        for (p, t) in sorted {
            self.str(p).str(t);
        }
        self
    }

    pub fn finish(self) -> String {
        hex::encode(self.0.finalize())
    }
}

/// Hash of every file of the corelib (computed once per process): the
/// corelib is checksum-verified when fetched, but it is plain files on disk.
pub fn corelib_fingerprint(corelib: &Path) -> Result<String> {
    static FP: OnceLock<(PathBuf, String)> = OnceLock::new();
    if let Some((p, h)) = FP.get()
        && p == corelib
    {
        return Ok(h.clone());
    }
    let mut files = Vec::new();
    let mut stack = vec![corelib.join("src")];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).with_context(|| format!("reading {}", d.display()))? {
            let p = e?.path();
            if p.is_dir() {
                stack.push(p);
            } else {
                let rel = p.strip_prefix(corelib).unwrap_or(&p).to_string_lossy().to_string();
                files.push((rel, std::fs::read(&p)?));
            }
        }
    }
    files.sort();
    let mut h = Sha256::new();
    for (p, b) in &files {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update((b.len() as u64).to_le_bytes());
        h.update(b);
    }
    let fp = hex::encode(h.finalize());
    let _ = FP.set((corelib.to_path_buf(), fp.clone()));
    Ok(fp)
}

fn entry_path(key: &str) -> Result<PathBuf> {
    Ok(dir()?.join(&key[..2]).join(format!("{key}.gz")))
}

/// The cached bytes for `key`, if present (and marks the entry as used).
pub fn get(key: &str) -> Option<Vec<u8>> {
    if !enabled() {
        return None;
    }
    let path = entry_path(key).ok()?;
    let f = std::fs::File::open(&path).ok()?;
    let mut out = Vec::new();
    flate2::read::GzDecoder::new(f).read_to_end(&mut out).ok()?;
    // Recency for eviction.
    if let Ok(f) = std::fs::File::options().append(true).open(&path) {
        let _ = f.set_modified(SystemTime::now());
    }
    Some(out)
}

/// Store `bytes` under `key` (atomically), then evict down to the size cap.
pub fn put(key: &str, bytes: &[u8]) -> Result<()> {
    if !enabled() {
        return Ok(());
    }
    let path = entry_path(key)?;
    std::fs::create_dir_all(path.parent().unwrap())?;
    // Per process and per call: threads of one process may store the same key.
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let tmp = path.with_extension(format!("tmp{}-{n}", std::process::id()));
    {
        let f = std::fs::File::create(&tmp)?;
        let mut gz = flate2::write::GzEncoder::new(std::io::BufWriter::new(f), flate2::Compression::fast());
        gz.write_all(bytes)?;
        gz.finish()?.flush()?;
    }
    std::fs::rename(&tmp, &path)?;
    evict(max_bytes())?;
    Ok(())
}

fn entries() -> Result<Vec<(PathBuf, u64, SystemTime)>> {
    let mut out = Vec::new();
    let Ok(top) = std::fs::read_dir(dir()?) else { return Ok(out) };
    for sub in top.flatten() {
        if !sub.path().is_dir() {
            continue;
        }
        for e in std::fs::read_dir(sub.path())?.flatten() {
            let Ok(m) = e.metadata() else { continue };
            if e.path().extension().is_some_and(|x| x == "gz") {
                out.push((e.path(), m.len(), m.modified().unwrap_or(SystemTime::UNIX_EPOCH)));
            }
        }
    }
    Ok(out)
}

/// Remove least recently used entries until the cache is under `cap` bytes.
fn evict(cap: u64) -> Result<()> {
    let mut es = entries()?;
    let mut total: u64 = es.iter().map(|e| e.1).sum();
    if total <= cap {
        return Ok(());
    }
    es.sort_by_key(|e| e.2);
    for (p, n, _) in es {
        if total <= cap {
            break;
        }
        if std::fs::remove_file(&p).is_ok() {
            total -= n;
        }
    }
    Ok(())
}

pub struct Stats {
    pub dir: PathBuf,
    pub entries: usize,
    pub bytes: u64,
    pub cap: u64,
}

pub fn stats() -> Result<Stats> {
    let es = entries()?;
    Ok(Stats { dir: dir()?, entries: es.len(), bytes: es.iter().map(|e| e.1).sum(), cap: max_bytes() })
}

/// Delete every entry. Returns (entries, bytes) removed.
pub fn clean() -> Result<(usize, u64)> {
    let es = entries()?;
    let n = es.len();
    let b = es.iter().map(|e| e.1).sum();
    let d = dir()?;
    if d.exists() {
        std::fs::remove_dir_all(&d).with_context(|| format!("removing {}", d.display()))?;
    }
    Ok((n, b))
}

/// A fresh, private directory for compiling a project from memory
/// (removed on drop), so concurrent compilations never share files.
pub struct Scratch(pub PathBuf);

impl Scratch {
    pub fn new() -> Result<Scratch> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static N: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!("hyperdrive-{}-{}", std::process::id(), N.fetch_add(1, Ordering::Relaxed)));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p)?;
        Ok(Scratch(p))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
