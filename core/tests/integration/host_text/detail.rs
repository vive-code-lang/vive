// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub mod detail {
    include!(env!("VIVE_DETAIL_MODULE"));
}

use detail::values::Counter;

#[cfg(escape)]
fn dangling<'a>(price: &'a Counter, counts: &'a mut [u32]) -> &'a [u8] {
    let codes = vec![3];
    detail::evaluate(price, &codes, counts, 0).unwrap().1
}

fn main() {
    let price = Counter { total: 42 };
    let total = {
        let codes = vec![3, 5, 7];
        let mut counts = [1, 2, 3];
        assert!(detail::evaluate(&price, &codes, &mut counts[..1], 2).is_none());
        let (_, tags, rows) = detail::evaluate(&price, &codes, &mut counts, 3).unwrap();
        assert!(tags.is_empty() && rows.is_empty());
        let (total, tags, rows) = detail::evaluate(&price, &codes, &mut counts, 1).unwrap();
        assert_eq!(tags.as_ptr(), codes[1..].as_ptr());
        rows[0] = 9;
        assert_eq!(counts, [1, 9, 3]);
        total
    };
    assert!(std::ptr::eq(total, &price.total));
}
