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

fn revert_data(b: @bytes::Bytes) -> Array<felt252> {
    let mut data = array!['hd_revert'];
    data.append_span(bytes::to_felts(b).span());
    data
}
