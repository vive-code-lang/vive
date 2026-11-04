// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R4 run 2 (intended rejection): bind the consuming closure first, so its kind is inferred from its body.
fn call_twice<F: Fn() -> usize>(f: F) -> usize { f() + f() }
fn main() {
    let s = String::from("abc");
    let c = move || { let t = s; t.len() };
    let n = call_twice(c);
    println!("{}", n);
}
