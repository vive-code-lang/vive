use std::collections::VecDeque;
use std::io::{self, BufRead};

struct Ticket {
    rank: u64,
    payload: Box<[u64; 2]>,
}

fn ticket(rank: u64, id: u64) -> Ticket {
    Ticket { rank, payload: Box::new([id, id ^ 90]) }
}

fn ring(n: usize, pivot: usize) -> Option<VecDeque<Ticket>> {
    if pivot > n { return None; }
    let mut ring = VecDeque::with_capacity(n);
    let key = |i: usize| ticket(2 * (i as u64 / 4), i as u64);
    for i in (0..pivot).rev() { ring.push_front(key(i)); }
    for i in pivot..n { ring.push_back(key(i)); }
    Some(ring)
}

fn search(n: usize, pivot: usize, query: u64, resident: bool) -> Option<u64> {
    let ring = ring(n, pivot)?;
    let outside;
    let needle = if resident {
        ring.get(usize::try_from(query).ok()?)?
    } else {
        outside = ticket(query, 1000);
        &outside
    };
    let lo = ring.partition_point(|item| item.rank < needle.rank);
    let hi = ring.partition_point(|item| item.rank <= needle.rank);
    let found = match ring.binary_search_by(|item| item.rank.cmp(&needle.rank)) {
        Ok(i) => { assert!((lo..hi).contains(&i)); true }
        Err(i) => { assert_eq!(i, lo); false }
    };
    let id = if found { ring[lo].payload[0] } else { 0 };
    Some((((lo * 257 + hi) * 257 + lo) as u64 * 2 + u64::from(found)) * 257 + id)
}

fn runs(n: usize, pivot: usize, index: u64, side: bool) -> Option<u64> {
    let ring = ring(n, pivot)?;
    let (a, b) = ring.as_slices();
    let item = (if side { b } else { a }).get(usize::try_from(index).ok()?);
    Some((a.len() as u64 * 257 + b.len() as u64) * 257 + item.map_or(0, |t| t.payload[0] + 1))
}

fn main() {
    let operation = if std::env::args().nth(1).as_deref() == Some("--runs") { runs } else { search };
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let [n, pivot, query, resident]: [u64; 4] = fields.try_into().unwrap();
        match operation(n as usize, pivot as usize, query, resident != 0) {
            Some(value) => println!("1 {value}"),
            None => println!("0 0"),
        }
    }
}
