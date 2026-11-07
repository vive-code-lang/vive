use std::cell::RefCell;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

#[derive(Default)]
struct Trace {
    compared: usize,
    disposed: usize,
    stop_dispose: usize,
    pending: Option<u64>,
    events: Vec<u64>,
    releases: Vec<u64>,
}

struct Ticket {
    id: u64,
    rank: u64,
    trace: Rc<RefCell<Trace>>,
}

impl Drop for Ticket {
    fn drop(&mut self) {
        let mut t = self.trace.borrow_mut();
        t.releases.push(self.id);
        if t.pending == Some(self.id) {
            t.pending = None;
            t.events.push((1 << 63) | self.id);
            t.disposed += 1;
            if t.disposed == t.stop_dispose {
                drop(t);
                panic!("requested duplicate disposal");
            }
        }
    }
}

fn rank(i: u64, shape: usize) -> u64 {
    match shape {
        0 => (i / 2) & 3,
        1 => 0,
        2 => i & 1,
        3 if i < 4 => i,
        3 => (i + 4) / 2,
        4 => (i + 1) / 2,
        _ => unreachable!(),
    }
}

fn write_words(values: &[u64]) {
    for value in values { print!(" {value}"); }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let args: Vec<usize> = line.split_whitespace().map(|v| v.parse().unwrap()).collect();
        let [n, shape, stop_compare, stop_dispose] = args[..] else { unreachable!() };
        let trace = Rc::new(RefCell::new(Trace { stop_dispose, ..Trace::default() }));
        let mut tickets: Vec<_> = (0..n as u64).map(|i| Ticket {
            id: i + 1, rank: rank(i, shape), trace: trace.clone(),
        }).collect();
        let ok = catch_unwind(AssertUnwindSafe(|| tickets.dedup_by(|later, earlier| {
            let mut t = trace.borrow_mut();
            t.compared += 1;
            t.events.push((later.id << 32) | earlier.id);
            if t.compared == stop_compare {
                drop(t);
                panic!("requested comparison");
            }
            let equal = later.rank == earlier.rank;
            if equal { t.pending = Some(later.id); }
            equal
        }))).is_ok();
        let retained: Vec<_> = tickets.iter().map(|x| x.id).collect();
        while let Some(ticket) = tickets.pop() { drop(ticket); }
        let t = trace.borrow();
        print!("{} {} {} |", u8::from(ok), t.compared, t.disposed);
        write_words(&retained);
        print!(" |");
        write_words(&t.events);
        print!(" |");
        write_words(&t.releases);
        println!();
    }
}
