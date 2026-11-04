// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R4 (intended rejection): the same shape, but the body consumes the capture, so the closure is only FnOnce.
fn call_twice<F: Fn() -> usize>(f: F) -> usize { f() + f() }
fn main() {
    let s = String::from("abc");
    let n = call_twice(move || { let t = s; t.len() });
    println!("{}", n);
}
