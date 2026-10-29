use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap,BTreeSet};
use std::io::{self, BufRead};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

type Drops = Rc<RefCell<Vec<(u64, u64)>>>;

struct Item {
    rank: u64,
    id: u64,
    data: Box<[u64; 2]>,
    address: usize,
    drops: Drops,
}

impl Item {
    fn new(rank: u64, id: u64, drops: &Drops) -> Self {
        let data = Box::new([id, id ^ 90]);
        let address = data.as_ptr() as usize;
        Self { rank, id, data, address, drops: drops.clone() }
    }
}
impl PartialEq for Item { fn eq(&self, other: &Self) -> bool { self.rank == other.rank } }
impl Eq for Item {}
impl Ord for Item { fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) } }
impl PartialOrd for Item { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl Drop for Item {
    fn drop(&mut self) {
        assert_eq!(self.address, self.data.as_ptr() as usize);
        assert_eq!(self.data[1], self.data[0] ^ 90);
        self.drops.borrow_mut().push((self.id, self.data[0]));
    }
}

fn event(kind: u64, key: u64, value: u64) -> u64 { (kind << 60) | (key << 32) | value }

fn ordered_key(n: u64, order: u64, i: u64) -> u64 {
    match order {
        0 => i + 1,
        1 => n - i,
        _ if i % 2 == 0 => i / 2 + 1,
        _ => n - i / 2,
    }
}

// Nonnegative stops interrupt creation of an original key or value.
// Other stops model caller-visible custody when a native allocation refuses.
fn history(n: u64, order: u64, mask: u64, halt: u64, stop: i64, drops: &Drops)
    -> (bool, bool, Vec<u64>) {
    let mut events = Vec::new();
    if stop == -2 { return (false, false, events); }
    let mut tree = BTreeMap::new();
    for i in 0..n {
        let rank = ordered_key(n, order, i);
        if stop == (2*i) as i64 { break; }
        let key = Item::new(rank, 1000+rank, drops);
        if stop == (2*i+1) as i64 { drop(key); break; }
        let value = Item::new(rank, 2000+rank, drops);
        assert!(tree.insert(key, value).is_none());
    }
    if stop >= 0 {
        while let Some((key, value)) = tree.pop_first() { drop(key); drop(value); }
        return (false, false, events);
    }
    let mut panic = false;
    if stop == -3 {
        events.push(event(4, 0, 0));
    } else {
        let mut ordinal = 0;
        panic = catch_unwind(AssertUnwindSafe(|| {
            tree.retain(|key, value| {
                let changed = value.data[0] + 256 + ordinal;
                value.data[0] = changed;
                value.data[1] = changed ^ 90;
                events.push(event(1, key.rank, changed));
                if ordinal == halt { panic!("predicate stopped"); }
                ordinal += 1;
                let keep = (mask >> (key.rank & 7)) & 1 != 0;
                if !keep { events.push(event(2, key.rank, changed)); }
                keep
            });
        })).is_err();
        events.push(event(3, 0, 0));
        let rank = n + 1;
        if stop != -4 {
            let key = Item::new(rank, 1000+rank, drops);
            if stop == -5 { drop(key); } else {
                let value = Item::new(rank, 2000+rank, drops);
                assert!(tree.insert(key, value).is_none());
            }
        }
    }
    let mut front = true;
    while let Some((key, value)) = if front { tree.pop_first() } else { tree.pop_last() } {
        events.push(event(5, key.rank, value.data[0]));
        drop(key);
        drop(value);
        front = !front;
    }
    (stop == -1, panic, events)
}

fn set_history(n: u64, order: u64, mask: u64, halt: u64, stop: i64, drops: &Drops)
    -> (bool, bool, Vec<u64>) {
    let mut events = Vec::new();
    if stop == -2 { return (false, false, events); }
    let mut tree = BTreeSet::new();
    for i in 0..n {
        if stop == i as i64 { break; }
        let rank = ordered_key(n,order,i);
        assert!(tree.insert(Item::new(rank,1000+rank,drops)));
    }
    if stop>=0 {
        while let Some(key)=tree.pop_first() { drop(key); }
        return (false,false,events);
    }
    let mut panic=false;
    if stop == -3 {
        events.push(event(4,0,0));
    } else {
        let mut ordinal=0;
        panic=catch_unwind(AssertUnwindSafe(|| {
            tree.retain(|key| {
                events.push(event(1,key.rank,key.data[0]));
                if ordinal==halt { panic!("predicate stopped"); }
                ordinal+=1;
                let keep=(mask>>(key.rank&7))&1!=0;
                if !keep { events.push(event(2,key.rank,key.data[0])); }
                keep
            });
        })).is_err();
        events.push(event(3,0,0));
        if stop != -4 {
            let rank=n+1;
            assert!(tree.insert(Item::new(rank,1000+rank,drops)));
        }
    }
    let mut front=true;
    while let Some(key) = if front { tree.pop_first() } else { tree.pop_last() } {
        events.push(event(5,key.rank,key.data[0]));
        drop(key);
        front=!front;
    }
    (stop == -1, panic, events)
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let run = if std::env::args().nth(1).as_deref()==Some("set") {set_history} else {history};
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let params: Vec<u64> = fields.by_ref().take(4).map(|s| s.parse().unwrap()).collect();
        let stop = fields.next().unwrap().parse().unwrap();
        let drops = Rc::new(RefCell::new(Vec::new()));
        let (ok, panic, events) = run(params[0], params[1], params[2], params[3], stop, &drops);
        print!("{} {}", u8::from(ok), u8::from(panic));
        for item in events { print!(" {item}"); }
        print!(" |");
        for (id, tag) in drops.borrow().iter() { print!(" {id}:{tag}"); }
        println!();
    }
}
