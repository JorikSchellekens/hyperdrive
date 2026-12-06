//! How a compiled contract's entry points end.

use super::bytes;
use super::ctx::Halt;

/// Result of the runtime object -> entry point return value or panic.
/// Return data is encoded as `[len, chunks...]`. A revert panics with
/// `['hd_revert', len, chunks...]`, which reverts the Starknet call.
pub fn finish_call(r: Result<(), Halt>) -> Span<felt252> {
    match r {
        Ok(()) => bytes::to_felts(@bytes::empty()).span(),
        Err(h) => match h {
            Halt::Return(b) => bytes::to_felts(@b).span(),
            Halt::Stop => bytes::to_felts(@bytes::empty()).span(),
            Halt::Revert(b) => core::panics::panic(revert_data(@b)),
            Halt::Invalid => core::panics::panic(array!['hd_invalid']),
        },
    }
}

/// Result of the creation object. Its return data (the runtime code) is
/// ignored: on Starknet the class already is the runtime object.
pub fn finish_constructor(r: Result<(), Halt>) {
    match r {
        Ok(()) => {},
        Err(h) => match h {
            Halt::Return(_) => {},
            Halt::Stop => {},
            Halt::Revert(b) => core::panics::panic(revert_data(@b)),
            Halt::Invalid => core::panics::panic(array!['hd_invalid']),
        },
    }
}

pub fn revert_data(b: @bytes::Bytes) -> Array<felt252> {
    let mut data = array!['hd_revert'];
    data.append_span(bytes::to_felts(b).span());
    data
}

// ---- class split (hd_lower::split) ---------------------------------------

/// `shr(224, calldataload(0))` of calldata given as `[len, 16-byte chunks...]`:
/// the value solc's dispatcher switches on.
pub fn dispatch_value(calldata: Span<felt252>) -> u32 {
    let w = bytes::load_word(@bytes::from_felts(calldata), 0);
    (w.high / 0x1000000000000000000000000).try_into().unwrap()
}

/// Run a call in split class `class` (library call: this contract's
/// storage, caller and address) and return its result; its panic, with its
/// data, becomes this frame's.
pub fn run_part(class: felt252, calldata: Span<felt252>, value: u256, is_static: bool, code_owner: felt252) -> Span<felt252> {
    let mut args = array![];
    calldata.serialize(ref args);
    value.serialize(ref args);
    is_static.serialize(ref args);
    code_owner.serialize(ref args);
    match starknet::syscalls::library_call_syscall(class.try_into().unwrap(), selector!("__hd_part"), args.span()) {
        // The returned Span, serialized: [n, felts...].
        Ok(r) => r.slice(1, r.len() - 1),
        Err(p) => core::panics::panic(p),
    }
}

/// Run the constructor in its split class.
pub fn run_ctor_part(class: felt252, args: Span<felt252>, value: u256) {
    let mut a = array![];
    args.serialize(ref a);
    value.serialize(ref a);
    match starknet::syscalls::library_call_syscall(class.try_into().unwrap(), selector!("__hd_ctor"), a.span()) {
        Ok(_) => {},
        Err(p) => core::panics::panic(p),
    }
}
