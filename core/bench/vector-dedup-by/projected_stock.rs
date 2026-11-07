use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{self, AssertUnwindSafe};

#[derive(Debug)]
struct Refused;

#[derive(Default)]
struct Trace {
    steps: u64,
    comparisons: u64,
    settled: u64,
    fail_call: u64,
    fail_equal: u64,
    fail_settle: u64,
    active: bool,
    dropped: Vec<u64>,
}

thread_local! { static TRACE: RefCell<Trace> = RefCell::new(Trace::default()); }

fn release(payload: &[u64; 2]) {
    assert_eq!(payload[0] ^ 90, payload[1]);
    let refuse = TRACE.with_borrow_mut(|trace| {
        trace.dropped.push(payload[0]);
        if !trace.active {
            return false;
        }
        trace.settled += 1;
        trace.settled == trace.fail_settle
    });
    if refuse {
        panic::panic_any(Refused);
    }
}

struct Item {
    id: u64,
    payload: Box<[u64; 2]>,
}

impl Drop for Item {
    fn drop(&mut self) {
        release(&self.payload);
    }
}

struct Key {
    rank: u64,
    token: Box<[u64; 2]>,
}

impl Drop for Key {
    fn drop(&mut self) {
        release(&self.token);
    }
}

impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool {
        let refuse = TRACE.with_borrow_mut(|trace| {
            trace.comparisons += 1;
            trace.comparisons == trace.fail_equal
        });
        if refuse {
            panic::panic_any(Refused);
        }
        self.rank == other.rank
    }
}

fn fold(digest: u64, value: u64) -> u64 {
    digest.wrapping_mul(33).wrapping_add(value)
}

fn case(adjacent: bool, [n, shape, fail_call, fail_equal, fail_settle]: [u64; 5]) {
    TRACE.with_borrow_mut(|trace| {
        *trace = Trace { fail_call, fail_equal, fail_settle, ..Trace::default() };
    });
    let mut items = Vec::with_capacity(n as usize);
    let mut original = Vec::new();
    for i in 0..n {
        let rank = match shape {
            1 => 0,
            2 => i & 1,
            _ => (i >> 1) & 3,
        };
        let id = i + 1;
        let tag = (rank << 8) + id;
        let item = Item { id, payload: Box::new([tag, tag ^ 90]) };
        original.push(std::ptr::from_ref(item.payload.as_ref()));
        items.push(item);
    }

    let touch = |item: &mut Item| {
        assert_eq!(original[item.id as usize - 1], std::ptr::from_ref(item.payload.as_ref()));
        let (serial, refuse) = TRACE.with_borrow_mut(|trace| {
            trace.steps += 1;
            (trace.steps, trace.steps == trace.fail_call)
        });
        let rank = (item.payload[0] >> 8) & 3;
        item.payload[0] += 65536;
        item.payload[1] = item.payload[0] ^ 90;
        if refuse {
            panic::panic_any(Refused);
        }
        (serial, rank)
    };
    TRACE.with_borrow_mut(|trace| trace.active = true);
    let outcome = panic::catch_unwind(AssertUnwindSafe(|| {
        if adjacent {
            items.dedup_by(|later, earlier| {
                let (_, a) = touch(later);
                let (_, b) = touch(earlier);
                a == ((b + 1) & 3)
            });
        } else {
            items.dedup_by_key(|item| {
                let (serial, rank) = touch(item);
                let tag = (1 << 31) + serial * 256 + item.id;
                Key { rank, token: Box::new([tag, tag ^ 90]) }
            });
        }
    }));
    let mut digest = match outcome {
        Ok(()) => 1,
        Err(reason) => {
            assert!(reason.is::<Refused>());
            2
        }
    };
    TRACE.with_borrow_mut(|trace| {
        trace.active = false;
        for value in [trace.steps, trace.comparisons, trace.settled, items.len() as u64] {
            digest = fold(digest, value);
        }
    });
    while let Some(item) = items.pop() {
        assert_eq!(original[item.id as usize - 1], std::ptr::from_ref(item.payload.as_ref()));
        digest = fold(fold(digest, item.id), item.payload[0]);
    }
    TRACE.with_borrow(|trace| {
        print!("{} {} {} {}", digest, trace.steps, trace.comparisons, trace.settled);
        for tag in &trace.dropped {
            print!(" {tag}");
        }
        println!();
    });
}

fn main() {
    let previous = panic::take_hook();
    panic::set_hook(Box::new(move |info| {
        if !info.payload().is::<Refused>() {
            previous(info);
        }
    }));
    let adjacent = std::env::args().any(|arg| arg == "--adjacent");
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        case(adjacent, fields.try_into().unwrap());
    }
}
