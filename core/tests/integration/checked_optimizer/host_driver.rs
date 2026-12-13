// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod names { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/equal_names.rs")); }
mod observed { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/observe_status.rs")); }
mod split { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/split_status.rs")); }
mod exchange { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/exchange.rs")); }
mod code { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/checked_code.rs")); }
mod scan { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/scan_status.rs")); }
mod window { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/window_status.rs")); }
mod guarded { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/guarded.rs")); }
mod dynamic { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/dynamic.rs")); }
include!(concat!(env!("VIVE_TEST_EXPORTS"), "/vive_value.rs"));
include!(concat!(env!("VIVE_TEST_EXPORTS"), "/vive_lookup_at.rs"));
include!(concat!(env!("VIVE_TEST_EXPORTS"), "/vive_lookup.rs"));
include!(concat!(env!("VIVE_TEST_EXPORTS"), "/vive_select.rs"));

struct Binding;
impl guarded::Host for Binding {
    type Point = u64;
    fn point_value(x: &u64) -> u64 { *x }
}
impl dynamic::Host for Binding {
    type Point = u64;
    fn point_value(x: &u64) -> u64 { *x }
}

mod concrete { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/concrete.rs")); }
mod swap { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/swap.rs")); }
mod ones { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/ones.rs")); }
mod cells { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/cells.rs")); }
mod skip { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/skip.rs")); }
mod tagged { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/tagged.rs")); }
mod halves { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/halves.rs")); }
mod root32 { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/root32.rs")); }
mod recursive { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/recursive.rs")); }

mod members { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/members.rs")); }

#[repr(u16)]
enum Phase { Waiting = 12, Ready = 513 }
#[repr(C)]
struct Values { prefix: u64, r#type: Phase, amount: u64 }
#[repr(C)]
struct Row {
    prefix: [usize; 3],
    values: Values,
    name: String,
    visits: std::cell::Cell<u64>,
}
#[repr(C)]
struct Group { header: usize, rows: Vec<Row> }
struct MemberHost;
impl members::Host for MemberHost {
    type Row = Row;
    type Group = Group;
    type Detail = Values;
    fn row_visits(row: &Row) -> u64 {
        let count = row.visits.get();
        row.visits.set(count + 1);
        count
    }
}

fn check_member_reads() {
    let row = Row { prefix: [0; 3], values: Values { prefix: 13, r#type: Phase::Ready, amount: 42 },
                    name: "α\0β".into(), visits: std::cell::Cell::new(1) };
    let mut group = Group { header: 71, rows: vec![row] };
    assert_eq!(members::evaluate(&group, &[], "other", 0), Err(7));
    assert_eq!(members::evaluate(&group, &[], "α\0β", 1), Err(7));
    assert_eq!(members::evaluate(&group, &[], "α\0β", 0), Ok(43));
    let empty = Group { header: 14, rows: vec![] };
    assert_eq!(members::evaluate(&empty, std::slice::from_ref(&group), "α\0β", 0), Ok(44));
    group.rows[0].values.r#type = Phase::Waiting;
    assert_eq!(members::evaluate(&group, &[], "α\0β", 0), Err(42));
    assert_eq!(group.rows[0].visits.get(), 3);
}

struct Observed;
impl concrete::Host for Observed {
    type Point = std::cell::Cell<u8>;
    fn point_value(x: &Self::Point) -> u64 { <Self as dynamic::Host>::point_value(x) }
}

impl dynamic::Host for Observed {
    type Point = std::cell::Cell<u8>;
    fn point_value(x: &Self::Point) -> u64 {
        let value = x.get();
        x.set(value + 1);
        u64::from(value)
    }
}

fn main() {
    let pair = vive_lookup_at::vv_obj_FieldPair { field_ready: 0, field_observed: 31 };
    let data = [7, 0, 255];
    let r = vive_lookup_at::call(&data, &pair, 2);
    assert!(r.ok && r.out_body.data == data[2..].as_ptr() && r.out_body.len == 1);
    let r = vive_lookup_at::call(&data, &pair, 4);
    assert!(r.refused && core::ptr::eq(r.out_reason, &pair.field_observed));

    #[repr(C)]
    struct Source { ready: bool, count: u64 }
    let read = |ready| unsafe { vive_lookup::call((&Source { ready, count: 9 } as *const Source).cast()) };
    use vive_lookup::values::{Missing, Reply};
    let refused = read(false);
    assert!(matches!(refused.out_reason.get(), Some(Missing::Denied)));
    assert!(refused.out_value.get().is_none());
    let found = read(true);
    let Some(Reply::Count(item)) = found.out_value.get() else { panic!("expected count") };
    assert_eq!((item.count, item.codes.data), (9, [2, 5, 7]));

    use vive_select::{Snapshot, values::{Amount, Request}};
    let mut request = Snapshot::new(Request::Credit(Amount { index: 5 }));
    let mut used = [1];
    let selected = vive_select::call(&mut request, &[], &mut used);
    assert!(selected.ok && selected.out0.field_index == 5);
    assert_eq!(used, [5]);
    assert!(request.get().is_none());
    assert!(!vive_select::call(&mut request, &[], &mut used).ok);

    use cells::values::Cell;
    let mut items = [Cell { ready: false, score: 0 }; 2];
    cells::evaluate(&mut items, 1, 2).unwrap()[0] = Cell { ready: true, score: 9 };
    assert_eq!((items[0].score, items[1].score), (258, 9));
    assert!(items.iter().all(|x| x.ready));

    let packet = b"a\0bc";
    assert!(std::ptr::eq(skip::evaluate(packet, 1).unwrap(), &packet[1..]));
    assert!(std::ptr::eq(skip::evaluate(packet, 5).unwrap_err(), &packet[..]));

    let tag = tagged::Array { data: *b"a\0" };
    let matched = {
        let local = tag;
        tagged::evaluate(&local, packet).unwrap()
    };
    assert!(std::ptr::eq(matched, &packet[..]));
    let expected = {
        let local = *b"b\0";
        tagged::evaluate(&tag, &local).unwrap_err()
    };
    assert!(std::ptr::eq(expected, &tag.data[..]));

    let mut bytes = [0; 4];
    for cut in 0..=4 {
        let (left, right) = halves::evaluate(&mut bytes, cut as u64).unwrap();
        assert_eq!((left.len(), right.len()), (cut, 4 - cut));
        left.fill(5);
        right.fill(7);
        assert_eq!(bytes, std::array::from_fn(|i| if i < cut { 5 } else { 7 }));
    }
    assert!(halves::evaluate(&mut bytes, 5).is_none());
    assert_eq!(bytes, [5; 4]);

    check_member_reads();
    let live = [std::cell::Cell::new(5), std::cell::Cell::new(19)];
    assert_eq!(dynamic::evaluate::<Observed>(&live, 1), Some(19));
    assert_eq!(dynamic::evaluate::<Observed>(&live, 2), None);
    assert_eq!(concrete::evaluate(&live, 0), Some(5));
    assert_eq!([live[0].get(), live[1].get()], [6, 20]);
    let mut dest = [0xa5; 7];
    let input = [1, 2, 3, 4, 5, 6];
    assert_eq!(swap::evaluate(&input, &mut dest), Some(0x010203040506));
    assert_eq!(dest, [6, 5, 4, 3, 2, 1, 0xa5]);
    assert_eq!(swap::evaluate(&input[..5], &mut dest), None);
    let mut pos = 0;
    assert_eq!(ones::evaluate(&[7], &mut pos, 2), None);
    assert_eq!(ones::evaluate(&[7], &mut pos, 3), Some(3));
    assert_eq!(pos, 4);
    assert_eq!(root32::evaluate(u64::from(4f32.to_bits())), Some(u64::from(2f32.to_bits())));
    assert_eq!(recursive::evaluate(3), Some(()));
    assert_eq!(names::evaluate("field\0α", "field\0β"), Some(0));
    assert_eq!(names::evaluate("field\0α", "field\0α"), Some(1));
    assert_eq!(scan::evaluate(&[3, 17, 200, 2], 4), Err((2, 200)));
    assert_eq!(scan::evaluate(&[3, 17], 4), Err((2, 17)));
    assert_eq!(scan::evaluate(&[], 0), Ok((0, 999)));
    for i in [15, 16, 31, 32] {
        let mut bytes = [65; 48];
        bytes[i] = 200;
        assert_eq!(scan::evaluate(&bytes, 48), Err((i as u64, 200)));
    }
    assert_eq!(scan::evaluate(&[65; 33], 48), Err((33, 65)));
    assert_eq!(window::evaluate(&[6]), Err((6, 888, 999)));
    assert_eq!(window::evaluate(&[6, 7, 8]), Ok((6, 7, 8)));
    assert_eq!(observed::evaluate(0), Some(7));
    assert_eq!(observed::evaluate(8), Some(17));
    assert_eq!(split::evaluate(0), Err(7));
    assert_eq!(split::evaluate(8), Ok((8, 9)));
    assert_eq!(exchange::evaluate(1, 9, true), Ok((9, 2)));
    assert_eq!(exchange::evaluate(1, 9, false), Err((2, 9)));
    assert_eq!(code::evaluate(5, true), Ok(42));
    assert_eq!(code::evaluate(9, false), Err(9));
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let rejected = std::panic::catch_unwind(|| code::evaluate(2, false));
    std::panic::set_hook(hook);
    assert!(rejected.is_err());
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
