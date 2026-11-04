// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R2 (accepted): handles to pinned storage are themselves movable; moving a record that holds one
// does not move the pointee. Safe Rust only.
use std::marker::PhantomPinned;
use std::pin::Pin;
struct Stable { value: u64, _pin: PhantomPinned }
struct ByHandle { inner: Pin<Box<Stable>> }
fn assert_unpin<T: Unpin>() {}
#[inline(never)]
fn relocate(r: ByHandle) -> ByHandle { r }
fn main() {
    assert_unpin::<Box<Stable>>();
    assert_unpin::<Pin<Box<Stable>>>();
    assert_unpin::<&Stable>();
    assert_unpin::<ByHandle>();
    let r = ByHandle { inner: Box::pin(Stable { value: std::hint::black_box(7), _pin: PhantomPinned }) };
    let before: *const Stable = &*r.inner;
    let moved = relocate(r);
    let after: *const Stable = &*moved.inner;
    println!("handle types are Unpin; pointee unchanged after moving the record={}; value={}",
             std::ptr::eq(before, after), moved.inner.value);
}
