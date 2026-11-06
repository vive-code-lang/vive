// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod names { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/equal_names.rs")); }
mod observed { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/observe_status.rs")); }
mod split { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/split_status.rs")); }
mod scan { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/scan_status.rs")); }
mod window { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/window_status.rs")); }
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
    assert_eq!(names::evaluate("field\0α", "field\0β"), Some(0));
    assert_eq!(names::evaluate("field\0α", "field\0α"), Some(1));
    assert_eq!(scan::evaluate(&[3, 17, 200, 2], 4), (false, 2, 200));
    assert_eq!(scan::evaluate(&[3, 17], 4), (false, 2, 17));
    assert_eq!(scan::evaluate(&[], 0), (true, 0, 999));
    for i in [15, 16, 31, 32] {
        let mut bytes = [65; 48];
        bytes[i] = 200;
        assert_eq!(scan::evaluate(&bytes, 48), (false, i as u64, 200));
    }
    assert_eq!(scan::evaluate(&[65; 33], 48), (false, 33, 65));
    assert_eq!(window::evaluate(&[6]), (false, 6, 888, 999));
    assert_eq!(window::evaluate(&[6, 7, 8]), (true, 6, 7, 8));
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
