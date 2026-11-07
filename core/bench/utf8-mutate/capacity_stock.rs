use std::panic::{catch_unwind, AssertUnwindSafe};

unsafe extern "C" {
    fn vive_text_storage(
        src: *const u8, n: usize, output: *mut u8, limit: usize,
        extra: u64, action: u64, first: u64, stop: u64, floor: u64,
        accepted: *mut u64, size: *mut u64, capacity: *mut u64,
    ) -> bool;
    fn storage_trace_begin(failure: i32);
    fn storage_trace_end(sizes: *mut usize) -> usize;
}

#[derive(Clone, Copy)]
struct Case<'a> {
    input: &'a [u8],
    extra: usize,
    action: u64,
    first: usize,
    stop: usize,
    floor: usize,
}

struct Outcome {
    accepted: bool,
    text: String,
    capacity: usize,
}

struct Stock {
    before: Outcome,
    after: Outcome,
    sizes: Vec<usize>,
    setup_attempts: usize,
}

fn rounded(capacity: usize) -> usize {
    capacity.next_multiple_of(8)
}

fn extend(text: &mut String, first: usize, stop: usize) -> bool {
    if text.get(first..stop).is_some() {
        text.extend_from_within(first..stop);
        return true;
    }
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let result = catch_unwind(AssertUnwindSafe(|| text.extend_from_within(first..stop)));
    std::panic::set_hook(hook);
    assert!(result.is_err());
    false
}

fn stock(case: Case<'_>) -> Option<Stock> {
    let mut text = String::from_utf8(case.input.to_vec()).ok()?;
    let mut sizes = Vec::new();
    if !text.is_empty() {
        sizes.push(rounded(text.capacity()));
    }
    let initial = rounded(text.capacity());
    text.reserve_exact(case.extra);
    let prepared = text.capacity();
    if rounded(prepared) > initial {
        sizes.push(rounded(prepared));
    }
    let setup_attempts = sizes.len();
    let before = Outcome { accepted: false, capacity: prepared, text: text.clone() };
    let accepted = match case.action {
        0 => extend(&mut text, case.first, case.stop),
        1 => { text.shrink_to(case.floor); true }
        2 => { text.shrink_to_fit(); true }
        _ => unreachable!(),
    };
    let capacity = text.capacity();
    if rounded(capacity) != rounded(prepared) && capacity != 0 {
        sizes.push(rounded(capacity));
    }
    Some(Stock { before, after: Outcome { accepted, text, capacity }, sizes, setup_attempts })
}

#[derive(Default)]
struct Totals {
    calls: usize,
    refused_setup: usize,
    refused_operation: usize,
    refused_alloc: usize,
}

fn check(case: Case<'_>, all_failures: bool, tape: bool, totals: &mut Totals) {
    const SENTINEL: u8 = 0xa5;
    let model = stock(case);
    let requests = model.as_ref().map(|m| m.sizes.as_slice()).unwrap_or_default();
    let failures = if all_failures { requests.len() as i32 } else { -1 };
    for failure in -1..=failures {
        let fail = usize::try_from(failure).unwrap_or(usize::MAX);
        let want = model.as_ref().and_then(|m| {
            if fail < m.setup_attempts { None }
            else if fail < m.sizes.len() { Some(&m.before) }
            else { Some(&m.after) }
        });
        let limit = 2 * case.input.len();
        let mut output = vec![SENTINEL; limit + 2];
        let (mut accepted, mut size, mut capacity) = (u64::MAX, u64::MAX, u64::MAX);
        let mut sizes = [0usize; 4];
        let (ok, attempts) = unsafe {
            storage_trace_begin(failure);
            let ok = vive_text_storage(
                case.input.as_ptr(), case.input.len(), output.as_mut_ptr().add(1), limit,
                case.extra as u64, case.action, case.first as u64, case.stop as u64, case.floor as u64,
                &mut accepted, &mut size, &mut capacity,
            );
            (ok, storage_trace_end(sizes.as_mut_ptr()))
        };
        assert_eq!(ok, want.is_some());
        let expected_attempts = if fail < requests.len() { fail + 1 } else { requests.len() };
        assert_eq!(&sizes[..attempts], &requests[..expected_attempts]);
        if let Some(out) = want {
            assert_eq!((accepted, size, capacity), (u64::from(out.accepted), out.text.len() as u64, out.capacity as u64));
            assert_eq!(&output[1..1+out.text.len()], out.text.as_bytes());
            assert!(output[1+out.text.len()..].iter().all(|&b| b == SENTINEL));
            totals.refused_operation += usize::from(!out.accepted);
        } else {
            assert_eq!((accepted, size, capacity), (u64::MAX, u64::MAX, u64::MAX));
            assert!(output.iter().all(|&b| b == SENTINEL));
            totals.refused_setup += 1;
        }
        assert_eq!(output[0], SENTINEL);
        totals.calls += 1;
        totals.refused_alloc += usize::from(fail < requests.len());
        if tape {
            print!("{} {} {} {} {} {} {} {} {} {} {} {}", case.input.len(), case.extra, case.action,
                case.first, case.stop, case.floor, failure+1, u8::from(ok), accepted, size, capacity, attempts);
            for byte in case.input.iter().chain(&output[1..1+limit]) { print!(" {byte}"); }
            println!();
        }
    }
}

fn main() {
    let mode = std::env::args().nth(1);
    let tape = mode.as_deref() == Some("reference");
    if mode.as_deref() == Some("fixture") {
        let mut s = String::from("a😀é");
        s.reserve_exact(41);
        s.extend_from_within(1..7);
        assert!(!extend(&mut s, 2, 5));
        s.shrink_to(19);
        s.shrink_to_fit();
        println!("{}", (s.len()*131+s.capacity())*131+usize::from(s.as_bytes()[12]));
        return;
    }
    let mut totals = Totals::default();
    let mut scalars = 0;
    if !tape {
        for c in (0..=0x10ffff).filter_map(char::from_u32) {
            let mut storage = [0; 4];
            let input = c.encode_utf8(&mut storage).as_bytes();
            check(Case { input, extra: 0, action: 0, first: 0, stop: input.len(), floor: 0 }, false, false, &mut totals);
            scalars += 1;
        }
    }
    let samples: &[&[u8]] = &[b"", b"abc", "aÉ😀z".as_bytes(), b"01234567", b"012345678", "δz😂aX".as_bytes(), &[0x80], &[0xed, 0xa0, 0x80]];
    for &input in samples {
        let n = input.len();
        let extras: &[usize] = if tape { &[0, 9] } else { &[0, 1, 7, 8, 9, 17, 41] };
        for &extra in extras {
            let base = Case { input, extra, action: 0, first: 0, stop: n, floor: 0 };
            let ranges = if tape { vec![(0,n),(1,n),(n,n),(2,1)] } else {
                (0..=n+1).flat_map(|lo| (0..=n+1).map(move |hi| (lo,hi))).chain([(usize::MAX,n),(0,usize::MAX)]).collect()
            };
            for (first, stop) in ranges { check(Case {first, stop, ..base}, true, tape, &mut totals); }
            for floor in [0,n.saturating_sub(1),n,n+1,n+7,n+8,n+9,n+extra,usize::MAX] {
                check(Case {action:1, floor, ..base}, true, tape, &mut totals);
            }
            check(Case {action:2, ..base}, true, tape, &mut totals);
        }
    }
    if !tape {
        println!("scalar_cases {scalars} calls {} refused_setup {} refused_operation {} refused_alloc {}",
            totals.calls, totals.refused_setup, totals.refused_operation, totals.refused_alloc);
    }
}
