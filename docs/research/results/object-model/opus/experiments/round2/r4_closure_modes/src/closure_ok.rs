// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R4 (accepted): a closure that only reads its capture is Fn.
fn call_twice<F: Fn() -> usize>(f: F) -> usize { f() + f() }
fn main() {
    let s = String::from("abc");
    let n = call_twice(|| s.len());
    println!("borrowing closure is Fn: {}", n);
}
