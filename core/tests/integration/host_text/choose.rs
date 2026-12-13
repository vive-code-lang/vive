// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub mod choose {
    include!(env!("VIVE_CHOOSE_MODULE"));
}

use choose::{evaluate, Array};

#[cfg(escape)]
fn dangling(first: &Array<u8, 4>) -> &[u8] {
    let other = vec![1, 2];
    evaluate(first, &other, 1).unwrap()
}

fn main() {
    let first = Array { data: [2, 5, 3, 8] };
    let other = [1, 4, 9, 16];
    let a = evaluate(&first, &other, 2).unwrap();
    let b = evaluate(&first, &other, 4).unwrap();
    assert_eq!((a.as_ptr(), a.len()), (first.data[1..].as_ptr(), 2));
    assert_eq!((b.as_ptr(), b.len()), (other.as_ptr(), 2));
    assert!(evaluate(&first, &other[..1], 4).is_none());
}
