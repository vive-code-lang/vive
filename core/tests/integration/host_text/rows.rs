// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub mod rows {
    include!(env!("VIVE_ROWS_MODULE"));
}

use rows::{evaluate, Bytes};

#[cfg(escape)]
fn dangling<'a>() -> Bytes<'a> {
    let data = vec![0, 255];
    Bytes::new(&data)
}

fn main() {
    let data = [9, 0, 255];
    let parts = [Bytes::new(&data), Bytes::new(&data[1..]), Bytes::new(&[])];
    let tail = evaluate(&parts, 1).unwrap();
    assert_eq!((tail.as_ptr(), tail.len()), (parts[1..].as_ptr(), 2));
    assert_eq!(tail[0].as_slice().as_ptr(), data[1..].as_ptr());
    assert_eq!(tail[0].as_slice(), &[0, 255]);
    assert!(tail[1].as_slice().is_empty());
    assert!(evaluate(&parts, 3).unwrap().is_empty());
    assert!(evaluate(&parts, 4).is_none());
}
