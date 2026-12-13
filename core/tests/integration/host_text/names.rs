// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod candidate {
    include!(env!("VIVE_NAMES_MODULE"));
}

struct Pair;
impl candidate::Host for Pair {
    type A_b = u64;
    type A = u64;
    fn ViveEsc_65_95_98__99(x: &u64) -> u64 { *x + 1 }
    fn ViveEsc_65__98_95_99(x: &u64) -> u64 { *x * 2 }
}

fn main() {
    let diff: candidate::values::r#abstract = candidate::evaluate::<Pair>(&10, &3).unwrap();
    assert_eq!(diff.r#type, 5);
}
