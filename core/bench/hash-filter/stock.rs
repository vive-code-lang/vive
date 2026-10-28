use std::collections::HashSet;
use std::hash::{BuildHasherDefault, DefaultHasher};
use std::io::{self, BufRead};

type Set = HashSet<Box<[u64; 2]>, BuildHasherDefault<DefaultHasher>>;

fn key(i: u64) -> Box<[u64; 2]> { Box::new([i, i ^ 90]) }

fn chosen(id: u64, predicate: u64) -> bool {
    match predicate { 0 => false, 1 => true, 2 => id & 1 == 0, 3 => id & 3 == 1, mode => id == mode-4 }
}

fn run(reserve: usize,n: u64,holes: bool,predicate: u64,limit: usize,refill: bool) {
    let mut set = Set::with_capacity_and_hasher(reserve, Default::default());
    for i in 0..n { assert!(set.insert(key(i))); }
    if holes { for i in (2..n).step_by(4) { assert!(set.remove(&key(i))); } }
    let order: Vec<_> = set.iter().map(|k| k[0]).collect();
    let addresses: std::collections::BTreeMap<_,_> = set.iter().map(|k| (k[0], (k as *const _, k.as_ptr()))).collect();
    let mut visited = Vec::new();
    let mut removed = Vec::new();
    for k in set.extract_if(|v| {
        assert_eq!(addresses[&v[0]], (v as *const _, v.as_ptr()));
        visited.push(v[0]);
        chosen(v[0], predicate)
    }).take(limit) {
        assert_eq!(k.as_ptr(), addresses[&k[0]].1);
        removed.push(k[0]);
    }
    let mut expected = Vec::new();
    let mut selected = Vec::new();
    for id in order {
        if selected.len()==limit { break; }
        expected.push(id);
        if chosen(id,predicate) { selected.push(id); }
    }
    assert_eq!(visited, expected);
    assert_eq!(removed, selected);
    let mut inserts = 0;
    if refill { for i in 0..=n { inserts += u64::from(set.insert(key(i))); } }
    let mask = |ids: &[u64]| ids.iter().fold(0, |m, &i| m | (1u64 << i));
    let survivors: Vec<_> = set.iter().map(|k| k[0]).collect();
    let mut retained = Set::with_capacity_and_hasher(reserve,Default::default());
    for i in 0..n { if !holes || i&3!=2 { retained.insert(key(i)); } }
    retained.retain(|k| !chosen(k[0],predicate));
    let retained_mask=retained.iter().fold(0,|m,k|m | (1u64<<k[0]));
    println!("{} {} {} {} {}",mask(&removed),mask(&visited),mask(&survivors),inserts,retained_mask);
}

fn main() {
    for line in io::stdin().lock().lines() {
        let words: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        run(words[0] as usize,words[1],words[2]!=0,words[3],words[4] as usize,words[5]!=0);
    }
}
