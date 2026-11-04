// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R2 (intended rejection): a record that stores the address-sensitive value inline inherits !Unpin.
use std::marker::PhantomPinned;
#[allow(dead_code)]
struct Stable { value: u64, _pin: PhantomPinned }
#[allow(dead_code)]
struct Inline { inner: Stable }
fn assert_unpin<T: Unpin>() {}
fn main() { assert_unpin::<Inline>(); }
