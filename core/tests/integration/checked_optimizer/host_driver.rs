// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod observed { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/observe_status.rs")); }
mod split { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/split_status.rs")); }
mod guarded { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/guarded.rs")); }
mod dynamic { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/dynamic.rs")); }
include!(concat!(env!("VIVE_TEST_EXPORTS"), "/vive_value.rs"));

struct Binding;
impl guarded::Host for Binding {
    type Point = u64;
    fn point_value(x: &u64) -> u64 { *x }
}
impl dynamic::Host for Binding {
    type Point = u64;
    fn point_value(x: &u64) -> u64 { *x }
}

fn main() {
    assert_eq!(observed::evaluate(0), Some(7));
    assert_eq!(observed::evaluate(8), Some(17));
    assert_eq!(split::evaluate(0), Err(7));
    assert_eq!(split::evaluate(8), Ok((8, 9)));
    let rows = [9, 41];
    for i in [0, 1, 2, u64::MAX] {
        let value = usize::try_from(i).ok().and_then(|i| rows.get(i)).copied();
        assert_eq!(dynamic::evaluate::<Binding>(&rows, i), value);
        assert_eq!(guarded::evaluate::<Binding>(&rows, i), value.map(|v| v + 1));
        // The C Point descriptor has one uint64_t field and this array outlives the call.
        let out = unsafe { vive_value::call(rows.as_ptr().cast(), rows.len(), i) };
        assert_eq!(out.ok.then_some(out.out_result), value.map(|v| v + 1));
    }
    assert_eq!(dynamic::evaluate::<Binding>(&[], 0), None);
}
