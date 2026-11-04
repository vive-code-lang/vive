// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::{marker::PhantomPinned, pin::Pin};
pub struct Stable { value: u64, _pin: PhantomPinned }
#[no_mangle]
#[inline(never)]
pub fn carry_pin(handle: Pin<Box<Stable>>) -> Pin<Box<Stable>> { handle }
#[inline(never)]
fn read_value(pointee: &Stable) -> u64 { pointee.value }
fn main() {
    // !Unpin does not prevent moving a value before it is pinned.
    let unpinned=Stable{value:std::hint::black_box(43),_pin:PhantomPinned};
    let before_pinning=unpinned;
    let handle=Box::pin(before_pinning);
    let before=handle.as_ref().get_ref() as *const Stable;
    // Ownership of the handle moves. Its pinned pointee does not.
    let transferred=carry_pin(handle);
    let after=transferred.as_ref().get_ref() as *const Stable;
    assert!(std::ptr::eq(before,after));
    let value=read_value(transferred.as_ref().get_ref());
    assert_eq!(value,43);
    println!("pinned pointee unchanged=true; private read=43; handle transfer accepted");
}
