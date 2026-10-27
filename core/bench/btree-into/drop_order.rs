use std::{cell::RefCell, cmp::Ordering, collections::{BTreeMap, BTreeSet}, io::{self, BufRead}, rc::Rc};

struct Tag(u64, Rc<RefCell<Vec<u64>>>);
impl Drop for Tag {
    fn drop(&mut self) { self.1.borrow_mut().push(self.0); }
}

struct Key { rank: u64, _tag: Tag }
impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool { self.rank == other.rank }
}
impl Eq for Key {}

fn visit<T>(mut iter: impl DoubleEndedIterator<Item=T>, mask: u64, limit: u64, rank: impl Fn(&T) -> u64) -> u64 {
    let mut h = 7u64;
    for i in 0..limit {
        let item = if mask.rotate_right(i as u32) & 1 == 0 { iter.next() } else { iter.next_back() };
        let Some(item) = item else { break };
        h = h.wrapping_mul(33).wrapping_add(rank(&item));
        drop(item);
    }
    drop(iter);
    h
}

fn main() {
    let map = std::env::args().nth(1).unwrap() == "map";
    for line in io::stdin().lock().lines() {
        let v: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let (n, mask, limit) = (v[0], v[2], v[3]);
        let log = Rc::new(RefCell::new(Vec::new()));
        let tag = |id| Tag(id, Rc::clone(&log));
        let key = |rank| Key { rank, _tag: tag(2 * rank) };
        let h = if map {
            let mut tree = BTreeMap::new();
            for i in (0..n).rev() { tree.insert(key(i), tag(2 * i + 1)); }
            visit(tree.into_iter(), mask, limit, |(key, _)| key.rank)
        } else {
            let mut tree = BTreeSet::new();
            for i in (0..n).rev() { tree.insert(key(i)); }
            visit(tree.into_iter(), mask, limit, |key| key.rank)
        };
        print!("{h}");
        for id in log.borrow().iter() { print!(" {id}"); }
        println!();
    }
}
