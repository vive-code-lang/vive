use std::cell::RefCell;
use std::collections::LinkedList;
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

type Drops = Rc<RefCell<Vec<(u64, u64)>>>;

struct Ticket {
    id: u64,
    word: Box<u64>,
    address: usize,
    drops: Drops,
}

impl Ticket {
    fn new(id: u64, drops: &Drops) -> Self {
        let word = Box::new(id);
        let address = (&*word as *const u64) as usize;
        Self { id, word, address, drops: Rc::clone(drops) }
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        assert_eq!(self.address, (&*self.word as *const u64) as usize);
        self.drops.borrow_mut().push((self.id, *self.word));
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let [n, layout, mask, halt, limit] = fields[..] else { panic!("bad case") };
        let drops = Rc::new(RefCell::new(Vec::new()));
        let events = RefCell::new(Vec::new());
        let mut list = LinkedList::new();
        for i in 0..n {
            let ticket = Ticket::new(i+1, &drops);
            if layout == 1 && i % 2 == 1 { list.push_front(ticket); } else { list.push_back(ticket); }
        }
        if layout == 2 {
            if let Some(front) = list.pop_front() { list.push_back(front); }
        }
        let mut visited = 0;
        let stopped = catch_unwind(AssertUnwindSafe(|| {
            let it = list.extract_if(|item| {
                let original = *item.word;
                *item.word += 256 + visited;
                events.borrow_mut().push((1 << 16) | *item.word);
                if visited == halt { panic!("predicate stopped"); }
                visited += 1;
                (mask >> (original & 7)) & 1 != 0
            });
            for item in it.take(limit as usize) {
                events.borrow_mut().push((2 << 16) | *item.word);
                drop(item);
            }
        })).is_err();
        let mut events = events.into_inner();
        events.push(3 << 16);
        list.push_back(Ticket::new(60000, &drops));
        while let Some(item) = list.pop_front() {
            events.push((4 << 16) | *item.word);
            drop(item);
        }
        print!("{}", u8::from(stopped));
        for value in events { print!(" {value}"); }
        print!(" |");
        for (id, value) in &*drops.borrow() { print!(" {id}:{value}"); }
        println!();
    }
}
