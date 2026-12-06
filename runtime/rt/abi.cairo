//! Typed Starknet ABI (crates/hd-lower/src/typed.rs). A compiled contract's
//! typed entry points (`transfer(to: ContractAddress, amount: u256)`) encode
//! their arguments as EVM calldata with these helpers, run the same code as
//! `__evm_call`, and decode the EVM return data into Cairo values. Nothing
//! here is a Yul builtin: it is the glue between the Starknet ABI and the
//! EVM ABI that solc's dispatcher reads.
//!
//! Spec: `put_*` append the EVM ABI encoding of one value (Solidity ABI
//! spec, "Formal Specification of the Encoding"); `get_*` read one value at a
//! byte offset of ABI-encoded data; `encode`/`decode` convert between Serde
//! felts and the EVM ABI for any type a descriptor describes. An address
//! argument (ContractAddress) becomes the 160-bit alias the contract sees as
//! `msg.sender` for that address (rt::alias::alias_of); an address result is
//! the 160-bit address itself (EthAddress).

use starknet::{EthAddress, SyscallResultTrait};
use super::bytes::{self, Bytes};
use super::ctx::Halt;
use super::word::pow2_128;

const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;
const TWO128: felt252 = 0x100000000000000000000000000000000;

/// A byte string under construction: whole big-endian 16-byte chunks, then
/// `acc`, the last `acc_len` (< 16) bytes, right-aligned.
#[derive(Drop)]
pub struct Buf {
    chunks: Array<u128>,
    acc: u128,
    acc_len: u32,
}

/// An empty buffer (the tail of a dynamic value).
pub fn buf() -> Buf {
    Buf { chunks: array![], acc: 0, acc_len: 0 }
}

/// Calldata starting with the 4-byte function selector `sel`.
pub fn call(sel: u32) -> Buf {
    Buf { chunks: array![], acc: sel.into(), acc_len: 4 }
}

/// Number of bytes in `b`.
pub fn len(b: @Buf) -> u32 {
    16 * b.chunks.len() + b.acc_len
}

/// Append the `n` (<= 16) bytes of `v` (v < 256^n), big-endian.
#[inline(never)]
pub fn put(ref b: Buf, v: u128, n: u32) {
    if n == 0 {
        return;
    }
    if b.acc_len == 0 {
        if n == 16 {
            b.chunks.append(v);
        } else {
            b.acc = v;
            b.acc_len = n;
        }
        return;
    }
    let total = b.acc_len + n;
    if total < 16 {
        b.acc = b.acc * pow2_128(8 * n) + v;
        b.acc_len = total;
        return;
    }
    // A full chunk: `acc`, then the leading 16 - acc_len bytes of v.
    let k = total - 16;
    let sk = pow2_128(8 * k);
    b.chunks.append(b.acc * pow2_128(8 * (16 - b.acc_len)) + v / sk);
    b.acc = v % sk;
    b.acc_len = k;
}

/// Append a 32-byte word.
#[inline(never)]
pub fn put_u256(ref b: Buf, w: u256) {
    put(ref b, w.high, 16);
    put(ref b, w.low, 16);
}

#[inline(never)]
pub fn put_bool(ref b: Buf, v: bool) {
    put_u256(ref b, if v { 1 } else { 0 });
}

/// A signed integer, sign-extended to 256 bits (intN for N <= 128).
#[inline(never)]
pub fn put_i128(ref b: Buf, v: i128) {
    let f: felt252 = v.into();
    if v < 0 {
        put_u256(ref b, u256 { high: 0xffffffffffffffffffffffffffffffff, low: (f + TWO128).try_into().unwrap() });
    } else {
        put_u256(ref b, u256 { high: 0, low: f.try_into().unwrap() });
    }
}

/// `bytesN` (N <= 31) given as the integer of its N bytes: left-aligned.
#[inline(never)]
pub fn put_bytes_n(ref b: Buf, v: felt252, n: u32) {
    let w: u256 = v.into();
    let s = 8 * (32 - n);
    let w = if s >= 128 { u256 { high: w.low * pow2_128(s - 128), low: 0 } } else { w * u256 { low: pow2_128(s), high: 0 } };
    put_u256(ref b, w);
}

/// The offset word of a dynamic value: `head` bytes of heads, then the tail so far.
#[inline(never)]
pub fn put_offset(ref b: Buf, head: u32, tail: @Buf) {
    let o: u32 = head + len(tail);
    put_u256(ref b, o.into());
}

/// Append all of `src`.
#[inline(never)]
pub fn append(ref b: Buf, src: Buf) {
    let Buf { chunks, acc, acc_len } = src;
    for c in chunks {
        put(ref b, c, 16);
    }
    put(ref b, acc, acc_len);
}

/// Zero bytes up to the next multiple of 32 (counted from the start of `b`
/// minus `base`).
fn pad(ref b: Buf, base: u32) {
    let mut k = (32 - (len(@b) - base) % 32) % 32;
    while k > 0 {
        let n = if k > 16 { 16 } else { k };
        put(ref b, 0, n);
        k -= n;
    }
}

/// `string` or `bytes`: length word, the bytes, zero padding.
#[inline(never)]
pub fn put_byte_array(ref b: Buf, s: @ByteArray) {
    put_u256(ref b, s.len().into());
    let base = len(@b);
    let mut ser: Array<felt252> = array![];
    s.serialize(ref ser);
    // [full words, word_0 .. word_{n-1}, pending_word, pending_word_len]
    let mut sp = ser.span();
    let n: u32 = (*sp.pop_front().unwrap()).try_into().unwrap();
    let mut i = 0;
    while i < n {
        put_bytes31(ref b, *sp.pop_front().unwrap(), 31);
        i += 1;
    }
    let pending = *sp.pop_front().unwrap();
    let plen: u32 = (*sp.pop_front().unwrap()).try_into().unwrap();
    put_bytes31(ref b, pending, plen);
    pad(ref b, base);
}

/// The `n` (<= 31) bytes of `w`, big-endian.
fn put_bytes31(ref b: Buf, w: felt252, n: u32) {
    let v: u256 = w.into();
    if n > 16 {
        put(ref b, v.high, n - 16);
        put(ref b, v.low, 16);
    } else {
        put(ref b, v.low, n);
    }
}

/// `[len, chunks...]`, the wire format of `__evm_call`.
#[inline(never)]
pub fn finish(b: Buf) -> Span<felt252> {
    let Buf { chunks, acc, acc_len } = b;
    let mut out: Array<felt252> = array![(16 * chunks.len() + acc_len).into()];
    for c in chunks {
        out.append(c.into());
    }
    if acc_len != 0 {
        out.append((acc * pow2_128(8 * (16 - acc_len))).into());
    }
    out.span()
}

/// `finish` as Bytes (constructor arguments).
pub fn finish_bytes(b: Buf) -> Bytes {
    bytes::from_felts(finish(b))
}

// ---- results ---------------------------------------------------------------

/// The return data of a typed call, or its revert as the same panic as
/// `__evm_call` (rt::entry::finish_call).
pub fn result(r: Result<(), Halt>) -> Bytes {
    match r {
        Ok(()) => bytes::empty(),
        Err(h) => match h {
            Halt::Return(b) => b,
            Halt::Stop => bytes::empty(),
            Halt::Revert(b) => {
                let mut data = array!['hd_revert'];
                data.append_span(bytes::to_felts(@b).span());
                core::panics::panic(data)
            },
            Halt::Invalid => core::panics::panic(array!['hd_invalid']),
        },
    }
}

/// The word at byte offset `off`.
#[inline(never)]
pub fn get_u256(r: @Bytes, off: u32) -> u256 {
    bytes::load_word(r, off)
}

/// A word that must fit in 32 bits (offsets, lengths, small uints).
#[inline(never)]
pub fn get_u32(r: @Bytes, off: u32) -> u32 {
    get_u256(r, off).try_into().expect('hd: abi word > u32')
}

pub fn get_u128(r: @Bytes, off: u32) -> u128 {
    get_u256(r, off).try_into().expect('hd: abi word > u128')
}

#[inline(never)]
pub fn get_bool(r: @Bytes, off: u32) -> bool {
    get_u256(r, off) != 0
}

/// A sign-extended intN word (N <= 128).
#[inline(never)]
pub fn get_i128(r: @Bytes, off: u32) -> i128 {
    let w = get_u256(r, off);
    let f: felt252 = w.low.into();
    if w.high == 0 {
        f.try_into().expect('hd: abi int out of range')
    } else {
        (f - TWO128).try_into().expect('hd: abi int out of range')
    }
}

/// `bytesN` (N <= 31): the integer of its N leading bytes.
#[inline(never)]
pub fn get_bytes_n(r: @Bytes, off: u32, n: u32) -> felt252 {
    let w = get_u256(r, off);
    let s = 8 * (32 - n);
    let v = if s >= 128 { u256 { low: w.high / pow2_128(s - 128), high: 0 } } else { w / u256 { low: pow2_128(s), high: 0 } };
    v.try_into().unwrap()
}

/// An address result: the 160-bit EVM address itself. An account's
/// Starknet address cannot be recovered from its alias (A-ALIAS); the
/// registry's `resolve` maps contract and claimed aliases back.
#[inline(never)]
pub fn get_eth_address(r: @Bytes, off: u32) -> EthAddress {
    let a: felt252 = (get_u256(r, off) & LOW160).try_into().unwrap();
    a.try_into().unwrap()
}

/// `string` or `bytes` at byte offset `p` (its length word).
#[inline(never)]
pub fn get_byte_array(r: @Bytes, p: u32) -> ByteArray {
    let n = get_u32(r, p);
    let start = p + 32;
    let mut s: ByteArray = "";
    let mut i = 0;
    while i + 16 <= n {
        s.append_word(bytes::chunk_at(r, start + i).into(), 16);
        i += 16;
    }
    let rest = n - i;
    if rest > 0 {
        let c = bytes::chunk_at(r, start + i) / pow2_128(8 * (16 - rest));
        s.append_word(c.into(), rest);
    }
    s
}

// ---- the codec: Serde felts <-> EVM ABI, driven by a type descriptor ------

// A typed entry point (crates/hd-lower/src/typed.rs) passes its
// Serde-encoded arguments, unparsed, and a type descriptor of its parameter
// tuple to `encode`, and a descriptor of its result tuple to `decode`. One
// codec, in the shared class HdAbi, serves every entry point of every
// contract (see "the shared codec class" below).
//
// A descriptor is a preorder list of felts, one type each:
//   [0, n] uintN      n = N / 8 bytes. Serde: u8..u128 one felt, u256 [low, high]
//   [1, n] intN       n = N / 8 bytes. Serde: i8..i128 one felt, wider as u256
//   [2]    bool       one felt, 0 or 1
//   [3]    address    ContractAddress (argument) or EthAddress (result): one felt
//   [8 + m] address   the same, for a contract with address mode m = 1..3
//                     (rt::alias): an argument maps as that contract sees it
//   [4, n] bytesN     N < 32: one felt (the N bytes as an integer); 32: u256
//   [5]    bytes, string: ByteArray
//   [6, T]    T[]     Array<T>: [len, elements...]
//   [7, k, T] T[k]    Array<T> of length k
//   [8, m, T1..Tm]    tuple or struct: the fields in order
// Spec: the Solidity ABI ("Formal Specification of the Encoding"): static
// types inline in the head, dynamic ones as an offset word in the head and
// their encoding in the tail.

#[inline(never)]
fn tag(d: Span<felt252>, i: u32) -> u32 {
    (*d.at(i)).try_into().unwrap()
}

/// Index just after the type at `i`.
#[inline(never)]
fn skip(d: Span<felt252>, i: u32) -> u32 {
    let t = tag(d, i);
    if t == 0 || t == 1 || t == 4 {
        return i + 2;
    }
    if t == 6 {
        return skip(d, i + 1);
    }
    if t == 7 {
        return skip(d, i + 2);
    }
    if t == 8 {
        let m = tag(d, i + 1);
        let mut j = i + 2;
        let mut k = 0;
        while k < m {
            j = skip(d, j);
            k += 1;
        }
        return j;
    }
    i + 1
}

/// The types of a tuple's fields, or `n` copies of an array's element type.
#[inline(never)]
fn fields(d: Span<felt252>, i: u32, n: u32) -> Span<u32> {
    let t = tag(d, i);
    let mut out: Array<u32> = array![];
    if t == 8 {
        let m = tag(d, i + 1);
        let mut j = i + 2;
        let mut k = 0;
        while k < m {
            out.append(j);
            j = skip(d, j);
            k += 1;
        }
    } else {
        let e = if t == 6 { i + 1 } else { i + 2 };
        let mut k = 0;
        while k < n {
            out.append(e);
            k += 1;
        }
    }
    out.span()
}

/// Whether the type at `i` is dynamic (encoded in the tail).
#[inline(never)]
fn is_dyn(d: Span<felt252>, i: u32) -> bool {
    let t = tag(d, i);
    if t == 5 || t == 6 {
        return true;
    }
    if t == 7 {
        return is_dyn(d, i + 2);
    }
    if t == 8 {
        for f in fields(d, i, 0) {
            if is_dyn(d, *f) {
                return true;
            }
        }
    }
    false
}

/// Bytes the type at `i` takes in the head of a tuple.
#[inline(never)]
fn head_size(d: Span<felt252>, i: u32) -> u32 {
    if is_dyn(d, i) {
        return 32;
    }
    let t = tag(d, i);
    if t == 7 {
        return tag(d, i + 1) * head_size(d, i + 2);
    }
    if t == 8 {
        let mut n = 0;
        for f in fields(d, i, 0) {
            n += head_size(d, *f);
        }
        return n;
    }
    32
}

#[inline(never)]
fn next(ref s: Span<felt252>) -> felt252 {
    *s.pop_front().expect('hd: missing typed argument')
}

#[inline(never)]
fn next_u256(ref s: Span<felt252>) -> u256 {
    let low: u128 = next(ref s).try_into().expect('hd: bad typed argument');
    let high: u128 = next(ref s).try_into().expect('hd: bad typed argument');
    u256 { low, high }
}

/// Append the EVM ABI encoding of the value of type `d[i]` taken from the
/// Serde felts `s`: a static value inline, a dynamic one as the whole
/// encoding its offset points at.
#[inline(never)]
pub fn encode(ref b: Buf, d: Span<felt252>, i: u32, ref s: Span<felt252>) {
    let t = tag(d, i);
    if t == 0 || t == 1 {
        let n = tag(d, i + 1);
        if n > 16 {
            put_u256(ref b, next_u256(ref s));
        } else if t == 0 {
            let v: u128 = next(ref s).try_into().expect('hd: bad typed argument');
            put_u256(ref b, v.into());
        } else {
            let v: i128 = next(ref s).try_into().expect('hd: bad typed argument');
            put_i128(ref b, v);
        }
    } else if t == 2 {
        put_bool(ref b, next(ref s) != 0);
    } else if t == 3 || t > 8 {
        // Runs in HdAbi, shared by all address modes: the contract's mode
        // comes with the descriptor.
        let mode = if t == 3 {
            0
        } else {
            t - 8
        };
        put_u256(ref b, super::alias::alias_of_mode(next(ref s), mode));
    } else if t == 4 {
        let n = tag(d, i + 1);
        if n == 32 {
            put_u256(ref b, next_u256(ref s));
        } else {
            put_bytes_n(ref b, next(ref s), n);
        }
    } else if t == 5 {
        let v: ByteArray = Serde::deserialize(ref s).expect('hd: bad typed argument');
        put_byte_array(ref b, @v);
    } else if t == 6 {
        let n: u32 = next(ref s).try_into().expect('hd: bad typed argument');
        put_u256(ref b, n.into());
        encode_tuple(ref b, d, fields(d, i, n), ref s);
    } else if t == 7 {
        let k = tag(d, i + 1);
        let n: u32 = next(ref s).try_into().expect('hd: bad typed argument');
        assert(n == k, 'hd: wrong array length');
        encode_tuple(ref b, d, fields(d, i, k), ref s);
    } else {
        encode_tuple(ref b, d, fields(d, i, 0), ref s);
    }
}

/// Heads, then tails.
#[inline(never)]
fn encode_tuple(ref b: Buf, d: Span<felt252>, fs: Span<u32>, ref s: Span<felt252>) {
    let mut head = 0;
    for f in fs {
        head += head_size(d, *f);
    }
    let mut tail = buf();
    for f in fs {
        if is_dyn(d, *f) {
            put_offset(ref b, head, @tail);
            let mut x = buf();
            encode(ref x, d, *f, ref s);
            append(ref tail, x);
        } else {
            encode(ref b, d, *f, ref s);
        }
    }
    append(ref b, tail);
}

/// The Serde felts of the value of type `d[i]` whose encoding starts at
/// byte `p` of `r` (for a dynamic value, where its offset points).
#[inline(never)]
pub fn decode(r: @Bytes, d: Span<felt252>, i: u32, p: u32, ref o: Array<felt252>) {
    let t = tag(d, i);
    if t == 0 || t == 1 {
        let w = get_u256(r, p);
        if tag(d, i + 1) > 16 {
            o.append(w.low.into());
            o.append(w.high.into());
        } else if t == 0 {
            o.append(w.low.into());
        } else {
            o.append(get_i128(r, p).into());
        }
    } else if t == 2 {
        o.append(if get_bool(r, p) { 1 } else { 0 });
    } else if t == 3 || t > 8 {
        o.append(get_eth_address(r, p).into());
    } else if t == 4 {
        let n = tag(d, i + 1);
        if n == 32 {
            let w = get_u256(r, p);
            o.append(w.low.into());
            o.append(w.high.into());
        } else {
            o.append(get_bytes_n(r, p, n));
        }
    } else if t == 5 {
        get_byte_array(r, p).serialize(ref o);
    } else if t == 6 {
        let n = get_u32(r, p);
        o.append(n.into());
        decode_tuple(r, d, fields(d, i, n), p + 32, ref o);
    } else if t == 7 {
        let k = tag(d, i + 1);
        o.append(k.into());
        decode_tuple(r, d, fields(d, i, k), p, ref o);
    } else {
        decode_tuple(r, d, fields(d, i, 0), p, ref o);
    }
}

#[inline(never)]
fn decode_tuple(r: @Bytes, d: Span<felt252>, fs: Span<u32>, base: u32, ref o: Array<felt252>) {
    let mut off = 0;
    for f in fs {
        if is_dyn(d, *f) {
            decode(r, d, *f, base + get_u32(r, base + off), ref o);
        } else {
            decode(r, d, *f, base + off, ref o);
        }
        off += head_size(d, *f);
    }
}

/// A typed entry point: EVM calldata for selector `sel` and the Serde
/// arguments `args` of the parameter tuple described by `ins`.
#[inline(never)]
pub fn typed_calldata(sel: u32, ins: Span<felt252>, args: Span<felt252>) -> Span<felt252> {
    let mut s = args;
    let mut b = call(sel);
    encode(ref b, ins, 0, ref s);
    assert(s.len() == 0, 'hd: too many typed arguments');
    finish(b)
}

/// A typed entry point's result: the Serde felts of the result tuple
/// described by `outs`, from the EVM return data `r`.
#[inline(never)]
pub fn typed_result(r: @Bytes, outs: Span<felt252>) -> Span<felt252> {
    let mut o: Array<felt252> = array![];
    decode(r, outs, 0, 0, ref o);
    o.span()
}

/// Constructor arguments `[len, chunks...]` from the Serde felts of the
/// parameter tuple described by `ins`.
#[inline(never)]
pub fn typed_ctor_args(ins: Span<felt252>, args: Span<felt252>) -> Span<felt252> {
    let mut s = args;
    let mut b = buf();
    encode(ref b, ins, 0, ref s);
    assert(s.len() == 0, 'hd: too many ctor args');
    finish(b)
}

// ---- the static fast path --------------------------------------------------

// A function whose parameters and results are all static (uintN, intN,
// bool, address, bytes32, and fixed arrays and structs of these) has an
// encoding with one 32-byte word per leaf value, in order, and no tails. Its
// typed entry point encodes and decodes in the contract itself with the two
// functions below, then runs solc's dispatcher directly: no library call.
//
// A static descriptor is a u128 of 4-bit ops, the first op in the lowest
// bits, one op per leaf value (preorder), ending where the rest is 0:
//   1 uintN (N <= 128), bool   one felt
//   2 a 256-bit word           [low, high]: uint136..uint256, int136..int256, bytes32
//   3 intN, N <= 128           one felt (i8..i128)
//   5 address                  ContractAddress (argument) or EthAddress (result)
//   7 T[k]                     the Serde length k of a fixed array; the next
//                              8 bits are k, then the ops of its k elements
// bytesN with N < 32 (left-aligned in its word) is not a fast op: shifting
// it here costs more class size than it saves, so those functions keep the
// codec class. Each op encodes and decodes as `encode`/`decode` above do for
// its type, so both paths give the same calldata and the same Serde felts,
// with two differences on input no well-formed caller sends: a bool argument other
// than 0 or 1 is passed on as that word (solc's decoder then reverts, where
// the codec would read it as true), and results are taken to be encoded as
// solc encodes them (sign-extended ints, clean words), which the fast path
// does not re-check.

const TWO96: felt252 = 0x1000000000000000000000000;
const TWO127: felt252 = 0x80000000000000000000000000000000;
const TOP_BIT: u128 = 0x80000000000000000000000000000000;

/// `f` as a u128, or 0 with `ok` cleared (the caller panics once, after
/// its loop: a panic inside the loop would cost class size at every exit).
#[inline(never)]
fn to_u128(f: felt252, ref ok: bool) -> u128 {
    match f.try_into() {
        Some(x) => x,
        None => {
            ok = false;
            0
        },
    }
}

/// The next felt of `s`, 0 past the end (the caller checked the length).
fn pop0(ref s: Span<felt252>) -> felt252 {
    match s.pop_front() {
        Some(x) => *x,
        None => 0,
    }
}

/// Calldata from the Serde arguments `args` of the static parameter tuple
/// described by `ins`, as `[len, 16-byte chunks...]`: the selector, then one
/// word per leaf (Solidity ABI, static types: heads only), the chunks
/// shifted by the selector's 4 bytes. `head` is the selector, plus 2^32
/// times the calldata's length in bytes (4 + 32 per leaf), plus 2^64 times
/// the number of Serde felts the descriptor takes (both from the
/// descriptor, computed when the entry point is generated).
#[inline(never)]
pub fn fast_calldata(head: u128, ins: u128, args: Span<felt252>) -> Span<felt252> {
    let (rest, sel) = DivRem::div_rem(head, 0x100000000);
    let (n, len) = DivRem::div_rem(rest, 0x100000000);
    assert(args.len().into() == n, 'hd: wrong typed argument count');
    let mut s = args;
    let mut d = ins;
    let mut ok = true;
    let mut out: Array<felt252> = array![len.into()];
    // The last 4 bytes written, not yet in a chunk.
    let mut carry: felt252 = sel.into();
    while d != 0 {
        let (rest, op) = DivRem::div_rem(d, 16);
        d = rest;
        let f = pop0(ref s);
        if op == 7 {
            let (after, k) = DivRem::div_rem(rest, 256);
            d = after;
            if f != k.into() {
                ok = false;
            }
            continue;
        }
        let mut high: u128 = 0;
        let mut low: u128 = 0;
        if op == 5 {
            let a = super::alias::alias_of(f);
            high = a.high;
            low = a.low;
        } else if op == 3 {
            // i8..i128, sign-extended: x = v + 2^127 is in [0, 2^128), and
            // the low half of the word is v mod 2^128 = x xor 2^127.
            let x = to_u128(f + TWO127, ref ok);
            low = x ^ TOP_BIT;
            if x < TOP_BIT {
                high = 0xffffffffffffffffffffffffffffffff;
            }
        } else {
            low = to_u128(f, ref ok);
            if op == 2 {
                high = to_u128(pop0(ref s), ref ok);
            }
        }
        let (h, hr) = DivRem::div_rem(high, 0x100000000);
        let (l, lr) = DivRem::div_rem(low, 0x100000000);
        out.append(carry * TWO96 + h.into());
        out.append(hr.into() * TWO96 + l.into());
        carry = lr.into();
    }
    assert(ok, 'hd: bad typed argument');
    out.append(carry * TWO96);
    out.span()
}

/// The Serde felts of the static result tuple described by `outs` (ops
/// 1, 2, 3, 5 and 7) from the EVM return data `r` (word i of the tuple at
/// byte 32i; zero past the end, as `decode` reads it).
#[inline(never)]
pub fn fast_decode(r: Bytes, outs: u128) -> Span<felt252> {
    let mut o: Array<felt252> = array![];
    let mut d = outs;
    let mut cs: Span<u128> = r.chunks;
    while d != 0 {
        let (rest, op) = DivRem::div_rem(d, 16);
        d = rest;
        if op == 7 {
            let (after, k) = DivRem::div_rem(rest, 256);
            d = after;
            o.append(k.into());
            continue;
        }
        let high: u128 = match cs.pop_front() {
            Some(c) => *c,
            None => 0,
        };
        let mut v: felt252 = match cs.pop_front() {
            Some(c) => (*c).into(),
            None => 0,
        };
        if op == 5 {
            // The low 160 bits.
            v += (high % 0x100000000).into() * TWO128;
        }
        if op == 3 {
            if high != 0 {
                v -= TWO128;
            }
        }
        o.append(v);
        if op == 2 {
            o.append(high.into());
        }
    }
    o.span()
}

// ---- the shared codec class ------------------------------------------------

// For functions with dynamic types the codec runs in the shared class HdAbi
// (runtime/precompiles.cairo), declared once per network (and registered as
// 'hd.abi' for discovery), so a contract carries only its entry points: each
// passes its selector, two packed descriptors and its raw Serde felts to
// `typed`, one library call. HdAbi's class hash is deterministic for a
// hyperdrive build and embedded in the contract (`__hd_abi_class`).
//
// A packed descriptor is the descriptor above in felts of 31 bytes each,
// byte i of a felt being (felt >> 8i) & 0xff: the number of values, then
// the values, each in LEB128 (7 bits per byte, high bit set on all but the
// last byte). uintN and intN carry their width in bytes (N / 8).

/// Registry name of the codec class (`hyperdrive deploy` registers it).
pub const CLASS: felt252 = 'hd.abi';

/// The descriptor values of a packed descriptor.
pub fn unpack(p: Span<felt252>) -> Span<felt252> {
    let mut bytes: Array<u32> = array![];
    for f in p {
        let mut v: u256 = (*f).into();
        let mut i: u32 = 0;
        while i < 31 {
            bytes.append((v.low & 0xff).try_into().unwrap());
            v = v / 256;
            i += 1;
        }
    }
    let mut out: Array<felt252> = array![];
    let mut s = bytes.span();
    let count = leb(ref s);
    let mut k: u32 = 0;
    while k < count {
        out.append(leb(ref s).into());
        k += 1;
    }
    out.span()
}

fn leb(ref s: Span<u32>) -> u32 {
    let mut v: u32 = 0;
    let mut m: u32 = 1;
    loop {
        let b = *s.pop_front().expect('hd: bad descriptor');
        v += (b & 0x7f) * m;
        if b < 0x80 {
            break;
        }
        m *= 128;
    }
    v
}

/// Run in HdAbi, in the contract's context (library call): ABI-encode the
/// Serde arguments `args` for `sel`, run them through the contract's own
/// `__evm_call` (`__evm_staticcall` if `is_static`) by library call, so the
/// caller stays the caller, and return the Serde felts of the result.
/// A revert panics with `__evm_call`'s panic data.
pub fn run_typed(sel: u32, is_static: bool, ins: Span<felt252>, outs: Span<felt252>, args: Span<felt252>) -> Span<felt252> {
    let calldata = typed_calldata(sel, unpack(ins), args);
    let me = starknet::get_contract_address();
    let class = starknet::syscalls::get_class_hash_at_syscall(me).unwrap_syscall();
    let entry = if is_static { selector!("__evm_staticcall") } else { selector!("__evm_call") };
    let mut a = array![];
    calldata.serialize(ref a);
    let r = match starknet::syscalls::library_call_syscall(class, entry, a.span()) {
        Ok(r) => r,
        Err(p) => core::panics::panic(p),
    };
    // r is the serialized Span: [n, len, chunks...].
    typed_result(@bytes::from_felts(r.slice(1, r.len() - 1)), unpack(outs))
}

/// Run in HdAbi: the typed constructor's arguments as `[len, chunks...]`.
pub fn run_ctor_args(ins: Span<felt252>, args: Span<felt252>) -> Span<felt252> {
    typed_ctor_args(unpack(ins), args)
}

/// Library call `entry` of the codec class `class` (HdAbi's class hash,
/// embedded in the contract at build time: crates/hd-lower/src/contract.rs).
fn library_span(class: felt252, entry: felt252, args: Span<felt252>) -> Span<felt252> {
    match starknet::syscalls::library_call_syscall(class.try_into().unwrap(), entry, args) {
        // The returned Span, serialized: [n, felts...].
        Ok(r) => r.slice(1, r.len() - 1),
        Err(p) => core::panics::panic(p),
    }
}

/// A typed entry point with dynamic types (in the contract): HdAbi's class
/// hash, selector, static flag, packed descriptors of the parameter and
/// result tuples, raw Serde arguments; returns the raw Serde result. Runs
/// `run_typed` in HdAbi.
#[inline(never)]
pub fn typed(class: felt252, sel: u32, is_static: bool, ins: Span<felt252>, outs: Span<felt252>, args: Rest) -> Rest {
    let mut a = array![sel.into(), if is_static { 1 } else { 0 }];
    ins.serialize(ref a);
    outs.serialize(ref a);
    args.data.serialize(ref a);
    Rest { data: library_span(class, selector!("typed"), a.span()) }
}

/// The typed constructor (in the contract): its Solidity arguments as
/// `[len, chunks...]`, by `run_ctor_args` in HdAbi (class hash `class`).
#[inline(never)]
pub fn typed_ctor(class: felt252, ins: Span<felt252>, args: Span<felt252>) -> Span<felt252> {
    let mut a = array![];
    ins.serialize(ref a);
    args.serialize(ref a);
    library_span(class, selector!("ctor_args"), a.span())
}

// ---- constructor -------------------------------------------------------------

/// The rest of the constructor's calldata, unparsed (no length prefix): the
/// generated constructor reads one of three layouts from it (see
/// `CtorData`).
#[derive(Drop)]
pub struct Rest {
    pub data: Span<felt252>,
}

impl RestSerde of Serde<Rest> {
    fn serialize(self: @Rest, ref output: Array<felt252>) {
        output.append_span(self.data);
    }
    fn deserialize(ref serialized: Span<felt252>) -> Option<Rest> {
        let data = serialized;
        serialized = array![].span();
        Some(Rest { data })
    }
}

/// How the constructor was called. The first felt tells: a Starknet
/// address is below 2^251, so the two sentinels -1 and -2 never start a
/// typed call.
pub enum CtorData {
    /// `[-1, registry, len, chunks...]`: ABI-encoded Solidity arguments
    /// (the local runner, `hyperdrive deploy`).
    Raw: (felt252, Span<felt252>),
    /// `[-2, registry]`: `create` in another hyperdrive contract; the
    /// Solidity constructor runs later in `__hd_init`.
    Deferred: felt252,
    /// Anything else: `[registry, typed arguments...]` (the Starknet ABI).
    Typed: Span<felt252>,
}

pub fn ctor_data(rest: Rest) -> CtorData {
    let mut d = rest.data;
    let first = *d.at(0);
    if first == -1 {
        let _ = d.pop_front();
        let registry = *d.pop_front().unwrap();
        return CtorData::Raw((registry, d));
    }
    if first == -2 {
        assert(d.len() == 2, 'hd: bad deferred ctor data');
        return CtorData::Deferred(*d.at(1));
    }
    CtorData::Typed(d)
}

/// Deserialize one typed argument (constructor, or a forwarded entry point).
pub fn take<T, +Serde<T>>(ref d: Span<felt252>) -> T {
    Serde::deserialize(ref d).expect('hd: bad typed arguments')
}
