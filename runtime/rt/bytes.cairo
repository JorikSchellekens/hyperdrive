//! Immutable byte strings (calldata, returndata, code args) stored as
//! big-endian 16-byte chunks. Invariant: bytes past `len` in the last chunk
//! are zero, so reads past the end yield zeros, as the EVM requires.

use super::word::pow2_128;

#[derive(Copy, Drop, Serde, Debug)]
pub struct Bytes {
    pub chunks: Span<u128>,
    pub len: u32,
}

pub fn empty() -> Bytes {
    Bytes { chunks: array![].span(), len: 0 }
}

/// Decode `[len, chunk0, chunk1, ...]`, the wire format of hyperdrive
/// entry points, masking any bytes past `len` to restore the invariant.
pub fn from_felts(data: Span<felt252>) -> Bytes {
    let len: u32 = (*data[0]).try_into().expect('hd: bad length');
    assert(data.len() == (len + 15) / 16 + 1, 'hd: bad calldata chunks');
    from_felts_prefix(data)
}

/// Decode a `[len, chunks...]` prefix of `data`, ignoring anything after it
/// (Starknet appends its own felts, such as 'ENTRYPOINT_FAILED', to the
/// panic data of a failed call).
pub fn from_felts_prefix(data: Span<felt252>) -> Bytes {
    let len: u32 = (*data[0]).try_into().expect('hd: bad length');
    let n = (len + 15) / 16;
    assert(data.len() >= n + 1, 'hd: truncated bytes');
    let keep = len % 16; // bytes of the last chunk to keep, from the left
    // Chunks 0 .. full - 1 as they are, then the last one masked when it
    // is partial (chunk k is data[k + 1]).
    let full = if keep == 0 { n } else { n - 1 };
    let mut chunks: Array<u128> = array![];
    for d in data.slice(1, full) {
        chunks.append((*d).try_into().expect('hd: chunk > u128'));
    }
    if keep != 0 {
        let c: u128 = (*data[n]).try_into().expect('hd: chunk > u128');
        let drop = pow2_128(8 * (16 - keep));
        chunks.append((c / drop) * drop);
    }
    Bytes { chunks: chunks.span(), len }
}

/// Encode as `[len, chunk0, chunk1, ...]`.
pub fn to_felts(b: @Bytes) -> Array<felt252> {
    let mut out = array![b.len.into()];
    for c in b.chunks {
        out.append((*c).into());
    }
    out
}

#[inline]
pub fn chunk(b: @Bytes, k: u32) -> u128 {
    if k < b.chunks.len() { *b.chunks[k] } else { 0 }
}

/// The byte at `off` (0 past the end).
pub fn byte_at(b: @Bytes, off: u32) -> u8 {
    let c = chunk(b, off / 16);
    let shift = pow2_128(8 * (15 - off % 16));
    ((c / shift) & 0xff).try_into().unwrap()
}

/// The 16 bytes at byte offset `off` as a big-endian u128, zero past the
/// end (the window over chunks off / 16 and off / 16 + 1).
pub fn chunk_at(b: @Bytes, off: u32) -> u128 {
    let k = off / 16;
    let r = off % 16;
    if r == 0 {
        return chunk(b, k);
    }
    let s = pow2_128(8 * r); // 2^(8r)
    let t = pow2_128(8 * (16 - r)); // 2^(128 - 8r)
    join(chunk(b, k) % t, s, chunk(b, k + 1) / t)
}

/// Read the 32-byte big-endian word at byte offset `off`, zero-padded.
pub fn load_word(b: @Bytes, off: u32) -> u256 {
    let k = off / 16;
    let r = off % 16;
    if r == 0 {
        return u256 { high: chunk(b, k), low: chunk(b, k + 1) };
    }
    window(chunk(b, k), chunk(b, k + 1), chunk(b, k + 2), r)
}

/// The 32 bytes starting `r` bytes into the 48-byte window c0 c1 c2
/// (1 <= r <= 15). Inlined, so a constant `r` (calldataload at the ABI's
/// offsets 4 + 32i) makes s and t constants.
#[inline]
pub fn window(c0: u128, c1: u128, c2: u128, r: u32) -> u256 {
    let s = pow2_128(8 * r); // 2^(8r)
    let t = pow2_128(8 * (16 - r)); // 2^(128 - 8r)
    let high = join(c0 % t, s, c1 / t);
    let low = join(c1 % t, s, c2 / t);
    u256 { high, low }
}

/// `a * s + q` for a < t, q < s and s * t = 2^128 (a window over two
/// chunks): below 2^128 (MemoryProof: "a window is a u128"), so it is
/// computed exactly in felt252 arithmetic, without u128 overflow checks,
/// and converted back with one range check, which cannot fail.
#[inline]
pub fn join(a: u128, s: u128, q: u128) -> u128 {
    let v: felt252 = a.into() * s.into() + q.into();
    v.try_into().unwrap()
}

/// calldataload semantics for offsets given as u256.
pub fn load(b: @Bytes, off: u256) -> u256 {
    match off.try_into() {
        Some(o) => load_word(b, o),
        None => 0,
    }
}

/// Builds a Bytes value byte by byte.
#[derive(Drop)]
pub struct Builder {
    chunks: Array<u128>,
    cur: u128,
    n: u32,
}

pub fn builder() -> Builder {
    Builder { chunks: array![], cur: 0, n: 0 }
}

pub fn push(ref bld: Builder, byte: u8) {
    bld.cur = bld.cur * 0x100 + byte.into();
    bld.n += 1;
    if bld.n % 16 == 0 {
        bld.chunks.append(bld.cur);
        bld.cur = 0;
    }
}

/// Push a full aligned chunk (only valid when the builder is chunk-aligned).
pub fn push_chunk(ref bld: Builder, c: u128) {
    assert(bld.n % 16 == 0, 'hd: unaligned push');
    bld.chunks.append(c);
    bld.n += 16;
}

pub fn finish(bld: Builder) -> Bytes {
    let Builder { mut chunks, cur, n } = bld;
    let r = n % 16;
    if r != 0 {
        chunks.append(cur * pow2_128(8 * (16 - r)));
    }
    Bytes { chunks: chunks.span(), len: n }
}

/// concat(a, b): the bytes of a, then the bytes of b. Chunk k of the result
/// is a's chunk k below a's last partial chunk, that chunk filled from b's
/// first bytes, then 16-byte windows of b (zero past its end).
pub fn concat(a: @Bytes, b: @Bytes) -> Bytes {
    let n = a.len + b.len;
    let total = (n + 15) / 16;
    let q = a.len / 16;
    let r = a.len % 16;
    let mut chunks: Array<u128> = array![];
    let mut k = 0;
    while k < q {
        chunks.append(chunk(a, k));
        k += 1;
    }
    if r == 0 {
        let mut m = 0;
        while (q + m) < total {
            chunks.append(chunk_at(b, 16 * m));
            m += 1;
        }
    } else {
        chunks.append(chunk(a, q) + chunk_at(b, 0) / pow2_128(8 * r));
        let mut m = 1;
        while (q + m) < total {
            chunks.append(chunk_at(b, 16 * m - r));
            m += 1;
        }
    }
    Bytes { chunks: chunks.span(), len: n }
}
