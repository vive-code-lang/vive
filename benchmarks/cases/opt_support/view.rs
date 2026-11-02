// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub fn valid(p: usize, n: usize) -> bool { n == 0 || (p != 0 && p.checked_add(n - 1).is_some()) }
pub fn disjoint(a: usize, n: usize, b: usize, m: usize) -> bool {
    n == 0 || m == 0 || if a <= b { b - a >= n } else { a - b >= m }
}
pub fn admitted(p: usize, n: usize, out: *mut u64) -> bool {
    valid(p,n) && valid(out as usize,8) && disjoint(p,n,out as usize,8)
}
