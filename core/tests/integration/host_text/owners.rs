// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod first {
    include!(env!("VIVE_FIRST_MODULE"));
}

fn main() {
    assert_eq!(first::evaluate(&[u64::MAX, 42]), Some(u64::MAX));
    assert_eq!(first::evaluate(&[]), None);
}
