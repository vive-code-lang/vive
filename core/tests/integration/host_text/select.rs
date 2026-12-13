// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub mod select {
    include!(env!("VIVE_SELECT_MODULE"));
}

use select::values::{Amount, Request};

fn main() {
    let rows = [Amount { index: 7 }];
    let mut used = [99];
    assert_eq!(select::evaluate(Request::Idle, &rows, &mut used).unwrap().index, 7);
    let invalid = Request::Credit(Amount { index: 0 });
    assert!(select::evaluate(invalid, &rows, &mut used).is_none());
    let valid = Request::Credit(Amount { index: 2 });
    assert!(select::evaluate(valid, &[Amount { index: 9 }], &mut used).is_none());
    assert_eq!(used, [99]);
    assert_eq!(select::evaluate(valid, &rows, &mut used).unwrap().index, 2);
    assert_eq!(used, [2]);
}
