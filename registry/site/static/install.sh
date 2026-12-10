#!/bin/sh
# hyperdrive installer.
#
#   curl -fsSL https://hyperdrive.mempoolsurfer.com/install.sh | sh
#   curl -fsSL https://hyperdrive.mempoolsurfer.com/install.sh | sh -s -- --help
#
# 1. Detects the platform (macOS arm64/x86_64, Linux x86_64/aarch64).
# 2. If the GitHub release has a prebuilt tarball for it, downloads it,
#    checks its SHA-256 against the release's SHA256SUMS and installs the
#    binaries into ~/.hyperdrive/bin (or $HYPERDRIVE_INSTALL_DIR).
#    A checksum mismatch aborts the install.
# 3. Otherwise builds from source with
#    `cargo install --locked --git https://github.com/JorikSchellekens/hyperdrive hyperdrive`,
#    installing Rust through rustup first if cargo is missing (asks first).
# 4. Runs `hyperdrive doctor` (fetches solc and the Cairo corelib once).
# 5. Prints how to put the bin directory on PATH. It edits a shell profile
#    only with --modify-path.
#
# Rerunning it upgrades in place. Source:
# https://github.com/JorikSchellekens/hyperdrive/blob/main/registry/site/static/install.sh

set -eu

REPO_URL="${HYPERDRIVE_REPO_URL:-https://github.com/JorikSchellekens/hyperdrive}"
HD_HOME="${HYPERDRIVE_HOME:-$HOME/.hyperdrive}"
INSTALL_DIR="${HYPERDRIVE_INSTALL_DIR:-$HD_HOME/bin}"
MIN_RUST_MINOR=85

VERSION=""
FROM_SOURCE=0
ASSUME_YES="${HYPERDRIVE_YES:-0}"
RUN_DOCTOR=1
MODIFY_PATH=0
TMP=""

usage() {
    cat <<EOF
hyperdrive installer

Usage: install.sh [options]
       curl -fsSL https://hyperdrive.mempoolsurfer.com/install.sh | sh -s -- [options]

Options:
  --version <tag>   install this release tag (for example v0.1.0); default: latest
  --from-source     build with cargo even if a prebuilt binary exists
  -y, --yes         do not ask before installing Rust through rustup
  --no-doctor       skip 'hyperdrive doctor' (solc and Cairo corelib download)
  --modify-path     append the bin directory to your shell profile
  -h, --help        print this help

Environment:
  HYPERDRIVE_INSTALL_DIR  where binaries go (default: \$HYPERDRIVE_HOME/bin)
  HYPERDRIVE_HOME         hyperdrive's data directory (default: ~/.hyperdrive)
  HYPERDRIVE_YES=1        same as --yes
  HYPERDRIVE_REPO_URL     GitHub repository to install from (default: $REPO_URL)
EOF
}

say() { printf 'hyperdrive-install: %s\n' "$*"; }
err() { printf 'hyperdrive-install: error: %s\n' "$*" >&2; exit 1; }
need() { command -v "$1" >/dev/null 2>&1 || err "needs '$1' (not found on PATH)"; }
cleanup() { if [ -n "$TMP" ]; then rm -rf "$TMP"; fi; }

while [ $# -gt 0 ]; do
    case "$1" in
        --version)
            [ $# -ge 2 ] || err "--version needs a tag, for example --version v0.1.0"
            VERSION="$2"; shift 2 ;;
        --version=*) VERSION="${1#--version=}"; shift ;;
        --from-source) FROM_SOURCE=1; shift ;;
        -y|--yes) ASSUME_YES=1; shift ;;
        --no-doctor) RUN_DOCTOR=0; shift ;;
        --modify-path) MODIFY_PATH=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) err "unknown option '$1' (see --help)" ;;
    esac
done

# --- platform ---------------------------------------------------------------

detect_target() {
    os="$(uname -s)"
    arch="$(uname -m)"
    case "$os" in
        Darwin)
            # An x86_64 shell under Rosetta on Apple silicon: use the native build.
            if [ "$arch" = "x86_64" ] && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || echo 0)" = "1" ]; then
                arch=arm64
            fi
            case "$arch" in
                arm64|aarch64) echo aarch64-apple-darwin ;;
                x86_64) echo x86_64-apple-darwin ;;
                *) echo "" ;;
            esac ;;
        Linux)
            case "$arch" in
                x86_64|amd64) echo x86_64-unknown-linux-gnu ;;
                aarch64|arm64) echo aarch64-unknown-linux-gnu ;;
                *) echo "" ;;
            esac ;;
        *) echo "" ;;
    esac
}

sha256_of() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | awk '{print $1}'
    else
        err "needs sha256sum or shasum to verify the download"
    fi
}

# Ask a yes/no question on the terminal (stdin is the script under curl | sh).
confirm() {
    if [ "$ASSUME_YES" = "1" ]; then return 0; fi
    if ! { true </dev/tty; } 2>/dev/null; then
        err "$1 Rerun with -y (or HYPERDRIVE_YES=1) to accept without a terminal."
    fi
    printf 'hyperdrive-install: %s [y/N] ' "$1" >/dev/tty
    read -r answer </dev/tty || answer=""
    case "$answer" in y|Y|yes|YES) return 0 ;; *) return 1 ;; esac
}

# Copy a binary into INSTALL_DIR atomically (works while the old one runs).
place() {
    src="$1"; name="$2"
    cp "$src" "$INSTALL_DIR/.$name.new"
    chmod 755 "$INSTALL_DIR/.$name.new"
    mv -f "$INSTALL_DIR/.$name.new" "$INSTALL_DIR/$name"
    say "installed $INSTALL_DIR/$name"
}

# --- prebuilt ---------------------------------------------------------------

# Prints the latest release tag, or nothing if the repository has no release.
latest_tag() {
    url="$(curl -fsSLI -o /dev/null -w '%{url_effective}' "$REPO_URL/releases/latest" 2>/dev/null || true)"
    case "$url" in
        */releases/tag/*) echo "${url##*/releases/tag/}" ;;
        *) echo "" ;;
    esac
}

# Returns 0 if installed, 1 if there is no prebuilt binary to use.
# Exits on a checksum mismatch or a corrupt archive.
install_prebuilt() {
    target="$1"; tag="$2"
    asset="hyperdrive-$tag-$target.tar.gz"
    base="$REPO_URL/releases/download/$tag"
    say "downloading $base/$asset"
    code="$(curl -sSL --retry 3 -o "$TMP/$asset" -w '%{http_code}' "$base/$asset" 2>/dev/null || true)"
    case "$code" in
        200) ;;
        404) say "release $tag has no $asset"; return 1 ;;
        *) err "downloading $base/$asset failed (HTTP ${code:-no response}); check the network and rerun, or use --from-source" ;;
    esac
    if ! curl -fsSL --retry 3 -o "$TMP/SHA256SUMS" "$base/SHA256SUMS" 2>/dev/null; then
        err "release $tag has $asset but no SHA256SUMS; refusing to install an unverified binary"
    fi
    want="$(awk -v f="$asset" '$2 == f || $2 == "*" f {print $1}' "$TMP/SHA256SUMS")"
    [ -n "$want" ] || err "SHA256SUMS of $tag has no entry for $asset; refusing to install"
    got="$(sha256_of "$TMP/$asset")"
    if [ "$got" != "$want" ]; then
        err "checksum mismatch for $asset: expected $want, got $got. Nothing was installed."
    fi
    say "sha256 ok ($got)"
    mkdir "$TMP/x"
    tar -xzf "$TMP/$asset" -C "$TMP/x" || err "could not unpack $asset"
    dir="$TMP/x/hyperdrive-$tag-$target"
    [ -f "$dir/hyperdrive" ] || err "$asset does not contain hyperdrive-$tag-$target/hyperdrive"
    mkdir -p "$INSTALL_DIR"
    for bin in hyperdrive hdreg; do
        if [ -f "$dir/$bin" ]; then place "$dir/$bin" "$bin"; fi
    done
    return 0
}

# --- from source ------------------------------------------------------------

ensure_cargo() {
    if [ -f "${CARGO_HOME:-$HOME/.cargo}/env" ] && ! command -v cargo >/dev/null 2>&1; then
        # shellcheck disable=SC1091
        . "${CARGO_HOME:-$HOME/.cargo}/env"
    fi
    if ! command -v cargo >/dev/null 2>&1; then
        say "cargo is not installed. Building from source needs Rust 1.$MIN_RUST_MINOR or later."
        say "rustup (https://rustup.rs) installs it into ~/.cargo and ~/.rustup and adds ~/.cargo/bin to your shell profile."
        confirm "Install Rust with rustup now?" || err "Rust is required to build hyperdrive. Install it from https://rustup.rs and rerun."
        say "running the rustup installer"
        curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
        # shellcheck disable=SC1091
        . "${CARGO_HOME:-$HOME/.cargo}/env"
    fi
    minor="$(rustc --version 2>/dev/null | awk '{print $2}' | cut -d. -f2)"
    case "$minor" in
        ''|*[!0-9]*) say "could not read the rustc version; continuing" ;;
        *)
            if [ "$minor" -lt "$MIN_RUST_MINOR" ]; then
                if command -v rustup >/dev/null 2>&1; then
                    say "rustc 1.$minor is older than 1.$MIN_RUST_MINOR; running 'rustup update stable'"
                    rustup update stable
                else
                    err "rustc 1.$minor is older than 1.$MIN_RUST_MINOR; update Rust and rerun"
                fi
            fi ;;
    esac
}

install_source() {
    tag="$1"
    ensure_cargo
    need git
    set -- install --locked --git "$REPO_URL" --root "$TMP/root"
    if [ -n "$tag" ]; then set -- "$@" --tag "$tag"; fi
    set -- "$@" hyperdrive
    say "building from source: cargo $*"
    say "(a release build of the Cairo compiler; this takes several minutes)"
    cargo "$@"
    mkdir -p "$INSTALL_DIR"
    place "$TMP/root/bin/hyperdrive" hyperdrive
}

# --- PATH -------------------------------------------------------------------

profile_file() {
    case "${SHELL:-}" in
        */zsh) echo "${ZDOTDIR:-$HOME}/.zshrc" ;;
        */bash) if [ "$(uname -s)" = "Darwin" ]; then echo "$HOME/.bash_profile"; else echo "$HOME/.bashrc"; fi ;;
        */fish) echo "$HOME/.config/fish/conf.d/hyperdrive.fish" ;;
        *) echo "$HOME/.profile" ;;
    esac
}

path_line() {
    case "$1" in
        *.fish) echo "fish_add_path \"$INSTALL_DIR\"" ;;
        *) echo "export PATH=\"$INSTALL_DIR:\$PATH\"" ;;
    esac
}

report_path() {
    case ":$PATH:" in
        *":$INSTALL_DIR:"*)
            found="$(command -v hyperdrive 2>/dev/null || true)"
            if [ -n "$found" ] && [ "$found" != "$INSTALL_DIR/hyperdrive" ]; then
                say "warning: $found comes first on PATH and shadows $INSTALL_DIR/hyperdrive"
            fi
            return ;;
    esac
    profile="$(profile_file)"
    line="$(path_line "$profile")"
    if [ "$MODIFY_PATH" = "1" ]; then
        if [ -f "$profile" ] && grep -F "$line" "$profile" >/dev/null 2>&1; then
            say "$profile already adds $INSTALL_DIR to PATH"
        else
            mkdir -p "$(dirname "$profile")"
            printf '\n# hyperdrive\n%s\n' "$line" >>"$profile"
            say "added $INSTALL_DIR to PATH in $profile"
        fi
        say "open a new shell, or run: $line"
    else
        say "$INSTALL_DIR is not on PATH. Add it with:"
        echo
        echo "    echo '$line' >> $profile"
        echo "    $line"
        echo
        say "or rerun this installer with --modify-path"
    fi
}

# --- main -------------------------------------------------------------------

main() {
    need curl
    need uname
    need tar
    TMP="$(mktemp -d 2>/dev/null || mktemp -d -t hyperdrive-install)"
    trap cleanup EXIT INT TERM

    target="$(detect_target)"
    say "platform: $(uname -s) $(uname -m)${target:+ ($target)}"
    say "install directory: $INSTALL_DIR"

    installed=0
    if [ "$FROM_SOURCE" = "0" ] && [ -n "$target" ]; then
        tag="$VERSION"
        if [ -z "$tag" ]; then
            say "looking up the latest release of $REPO_URL"
            tag="$(latest_tag)"
        fi
        if [ -n "$tag" ]; then
            say "release: $tag"
            if install_prebuilt "$target" "$tag"; then installed=1; fi
        else
            say "no published release found"
        fi
    elif [ -z "$target" ]; then
        say "no prebuilt binaries for $(uname -s) $(uname -m)"
    fi
    if [ "$installed" = "0" ]; then
        install_source "$VERSION"
    fi

    "$INSTALL_DIR/hyperdrive" --version

    doctor_failed=0
    if [ "$RUN_DOCTOR" = "1" ]; then
        say "running 'hyperdrive doctor' (solc and the Cairo corelib into $HD_HOME)"
        "$INSTALL_DIR/hyperdrive" doctor || doctor_failed=1
    else
        say "skipped 'hyperdrive doctor'; run it once before compiling"
    fi

    report_path
    if [ "$doctor_failed" = "1" ]; then
        err "hyperdrive is installed, but 'hyperdrive doctor' failed (output above). Rerun: $INSTALL_DIR/hyperdrive doctor"
    fi
    say "done. Next: hyperdrive init (in a Foundry project), or see https://hyperdrive.mempoolsurfer.com/developers/"
}

main
