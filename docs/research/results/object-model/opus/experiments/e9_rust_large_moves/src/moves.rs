// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// E9: compiler-inserted physical moves of large values, and whether an observable failure depends on opt level.
const N: usize = 4 << 20; // 4 MiB payload

#[inline(never)]
fn boxed() -> Box<[u8; N]> { Box::new([7u8; N]) } // source: construct a value, then move it into the heap

#[inline(never)]
fn make_big() -> [u64; 4096] { let mut a = [0u64; 4096]; for (i, x) in a.iter_mut().enumerate() { *x = i as u64; } a }

#[inline(never)]
fn moved_twice() -> u64 { let a = make_big(); let b = a; let c = b; c.iter().fold(0u64, |s, x| s.wrapping_add(*x)) }

fn main() {
    // Run on a thread with a 1 MiB stack so the outcome does not depend on the host's ulimit.
    let h = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        let b = boxed();
        let s: u64 = b.iter().map(|&x| x as u64).sum();
        (s, moved_twice())
    }).unwrap();
    let (s, m) = h.join().unwrap();
    println!("boxed_sum={} moved_sum={}", s, m);
}
