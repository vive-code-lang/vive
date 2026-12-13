// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub mod post {
    include!(env!("VIVE_POST_MODULE"));
}

use post::values::{Amount, Counter, Request};

fn main() {
    let mut current = Counter { total: 8 };
    let quote = Counter { total: 2 };
    let fee = Counter { total: 3 };
    let credit = Request::Credit(Amount { index: 6 });
    let refused = post::evaluate(credit, &mut current, quote, &fee, false);
    assert!(matches!(refused, Err(Request::Credit(Amount { index: 6 }))));
    assert_eq!((current.total, quote.total, fee.total), (13, 2, 3));
    let posted = post::evaluate(Request::Idle, &mut current, quote, &fee, true);
    assert!(matches!(posted, Ok((Request::Idle, 18))));
}
