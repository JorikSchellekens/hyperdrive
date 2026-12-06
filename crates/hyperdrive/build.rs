//! Records the git commit hyperdrive is built from (`HD_COMMIT`), for
//! `hyperdrive verify` and attestations. `-dirty` marks a build with
//! uncommitted changes to tracked files. Set HD_GIT_COMMIT to override
//! (builds outside a git checkout).

use std::process::Command;

fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git").args(args).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn main() {
    println!("cargo:rerun-if-env-changed=HD_GIT_COMMIT");
    let commit = match std::env::var("HD_GIT_COMMIT") {
        Ok(c) => c,
        Err(_) => match git(&["rev-parse", "HEAD"]) {
            Some(c) => {
                let dirty = git(&["status", "--porcelain", "--untracked-files=no"]).is_some_and(|s| !s.is_empty());
                if dirty { format!("{c}-dirty") } else { c }
            }
            None => "unknown".into(),
        },
    };
    println!("cargo:rustc-env=HD_COMMIT={commit}");
    // Rerun when HEAD moves or the index changes (commits, staged edits).
    if let Some(dir) = git(&["rev-parse", "--absolute-git-dir"]) {
        println!("cargo:rerun-if-changed={dir}/HEAD");
        println!("cargo:rerun-if-changed={dir}/index");
        if let Some(r) = git(&["symbolic-ref", "-q", "HEAD"]) {
            if let Some(common) = git(&["rev-parse", "--git-common-dir"]) {
                let common = if std::path::Path::new(&common).is_absolute() { common } else { format!("{dir}/{common}") };
                let refpath = format!("{common}/{r}");
                // A packed ref has no file: watching it would rerun every build.
                if std::path::Path::new(&refpath).exists() {
                    println!("cargo:rerun-if-changed={refpath}");
                }
            }
        }
    }
}
