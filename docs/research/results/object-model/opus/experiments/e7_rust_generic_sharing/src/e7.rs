// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
fn main() {
    let v: Vec<u32> = std::hint::black_box(vec![1, 2, 3]);
    let a = vgen::work::<u32>(&v);
    let b = c1::c1_hash(&v);
    println!("same={} hash={:x}", a == b, a);
    let c = vgen::work_rec::<u32>(&v); let d = c1::c1_rec(&v);
    println!("rec_same={} rec={:x}", c == d, c);
}
