use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(vive_clock))]
use std::io::{self, BufRead};

struct Scheduled {
    rank: u64,
    payload: Box<u64>,
}

impl Scheduled {
    fn new(rank: u64, base: u64) -> Self {
        Self { rank, payload: Box::new(rank.wrapping_add(base)) }
    }

    fn finish(self, h: &mut u64) {
        fold(h, self.rank);
        fold(h, *self.payload);
    }
}

impl PartialEq for Scheduled {
    fn eq(&self, other: &Self) -> bool { self.rank == other.rank }
}
impl Eq for Scheduled {}
impl PartialOrd for Scheduled {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl Ord for Scheduled {
    fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) }
}

fn fold(h: &mut u64, x: u64) { *h = h.wrapping_mul(33).wrapping_add(x); }

#[cfg(not(vive_clock))]
fn set(n: u64, query: u64) -> u64 {
    let mut tree = BTreeSet::new();
    let mut h = 7;
    for i in (0..n).rev() { assert!(tree.insert(Scheduled::new(i, 100))); }
    let extra = Scheduled::new(query, 1000);
    if tree.contains(&extra) { extra.finish(&mut h); } else { assert!(tree.insert(extra)); }
    let query = Scheduled::new(query, 9000);
    fold(&mut h, *tree.get(&query).unwrap().payload);
    query.finish(&mut h);
    for item in tree { item.finish(&mut h); }
    h
}

#[cfg(not(vive_clock))]
fn map(n: u64, query: u64) -> u64 {
    let mut tree = BTreeMap::new();
    let mut h = 7;
    for i in (0..n).rev() {
        assert!(tree.insert(Scheduled::new(i, 100), i + 10000).is_none());
    }
    let query = Scheduled::new(query, 9000);
    if let Some((resident, _)) = tree.get_key_value(&query) {
        fold(&mut h, *resident.payload);
        let (key, value) = tree.remove_entry(&query).unwrap();
        key.finish(&mut h);
        fold(&mut h, value);
    }
    query.finish(&mut h);
    while let Some((key, value)) = tree.pop_first() {
        key.finish(&mut h);
        fold(&mut h, value);
    }
    h
}

type Ready = BTreeMap<Scheduled,Scheduled>;

fn build(n:u64,shape:u64) -> Ready {
    let mut tree = BTreeMap::new();
    for i in 0..n {
        let rank = if shape & 1 == 0 { i } else { n-1-i };
        assert!(tree.insert(Scheduled::new(rank,100), Scheduled::new(rank,200)).is_none());
    }
    tree
}

fn visit_recover(tree: &mut Ready, query:u64, mode:u64, h:&mut u64) {
    let incoming = Scheduled::new(query,1000);
    if let Some((resident,_)) = tree.get_key_value(&incoming) {
        fold(h, *resident.payload);
        let current = tree.get_mut(&incoming).unwrap();
        incoming.finish(h);
        if mode & 1 != 0 {
            std::mem::replace(current,Scheduled::new(query.wrapping_add(1),1999)).finish(h);
        }
    } else {
        fold(h, *incoming.payload);
        if mode & 1 != 0 {
            assert!(tree.insert(incoming,Scheduled::new(query.wrapping_add(1),1999)).is_none());
        } else {
            incoming.finish(h);
        }
    }
}

// Stock entry consumes an equal incoming key. This one-search control keeps
// the two scalar observations the workload needs before handing the key over.
fn visit_entry(tree: &mut Ready, query:u64, mode:u64, h:&mut u64) {
    use std::collections::btree_map::Entry;
    let incoming = Scheduled::new(query,1000);
    let kept = (incoming.rank,*incoming.payload);
    match tree.entry(incoming) {
        Entry::Occupied(mut pos) => {
            fold(h,*pos.key().payload);
            fold(h,kept.0);
            fold(h,kept.1);
            if mode & 1 != 0 { pos.insert(Scheduled::new(query.wrapping_add(1),1999)).finish(h); }
        }
        Entry::Vacant(pos) => {
            fold(h,*pos.key().payload);
            if mode & 1 != 0 { pos.insert(Scheduled::new(query.wrapping_add(1),1999)); }
            else { pos.into_key().finish(h); }
        }
    }
}

fn drain(mut tree:Ready,mut h:u64)->u64 {
    while let Some((key,value))=tree.pop_first() {
        key.finish(&mut h);
        value.finish(&mut h);
    }
    h
}

#[cfg(not(vive_clock))]
fn recovered(n:u64,query:u64,mode:u64,shape:u64,visit:impl Fn(&mut Ready,u64,u64,&mut u64))->u64 {
    let mut tree=build(n,shape);
    let mut h=7;
    visit(&mut tree,query,mode,&mut h);
    drain(tree,h)
}

#[cfg(vive_clock)]
fn many(n:u64,mode:u64,visit:impl Fn(&mut Ready,u64,u64,&mut u64))->u64 {
    let shape=mode&1;
    let mut tree=build(n,shape);
    let mut h=7;
    if mode>>1 != 0 {
        let (mut q,step) = if shape==0 { (0u64,1u64) } else { (109,2654435761) };
        for i in 0..n {
            let mut key = q & (n-1);
            if mode>>1==2 || (mode>>1==3 && i&1!=0) { key+=n; }
            visit(&mut tree,key,1,&mut h);
            q=q.wrapping_add(step);
        }
    }
    drain(tree,h)
}

#[cfg(vive_clock)]
#[no_mangle]
pub extern "C" fn run_entry_recover(n:u64,mode:u64,out:&mut u64)->bool {
    *out=many(n,mode,visit_recover); true
}

#[cfg(vive_clock)]
#[no_mangle]
pub extern "C" fn run_stock_entry(n:u64,mode:u64,out:&mut u64)->bool {
    *out=many(n,mode,visit_entry); true
}

#[cfg(not(vive_clock))]
fn split_off(n: u64, q: u64, shape: u64, reverse: u64, map: bool) -> u64 {
    let ranks = (0..n).map(|i| 2 * match shape {
        0 => i,
        1 => n - i - 1,
        _ => (31 * i + 17) % n,
    } + 1);
    let query = Scheduled::new(q, 3_000_000);
    let mut h = 7;
    if map {
        let mut low = BTreeMap::new();
        for r in ranks { assert!(low.insert(Scheduled::new(r, 1_000_000), Scheduled::new(r, 2_000_000)).is_none()); }
        let high = low.split_off(&query);
        query.finish(&mut h);
        let (first, second) = if reverse == 0 { (low, high) } else { (high, low) };
        for (k, v) in first { k.finish(&mut h); v.finish(&mut h); }
        fold(&mut h, 0xfeed);
        for (k, v) in second { k.finish(&mut h); v.finish(&mut h); }
    } else {
        let mut low = BTreeSet::new();
        for r in ranks { assert!(low.insert(Scheduled::new(r, 1_000_000))); }
        let high = low.split_off(&query);
        query.finish(&mut h);
        let (first, second) = if reverse == 0 { (low, high) } else { (high, low) };
        for k in first { k.finish(&mut h); }
        fold(&mut h, 0xfeed);
        for k in second { k.finish(&mut h); }
    }
    h
}

#[cfg(not(vive_clock))]
fn main() {
    let kind = std::env::args().nth(1).unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace().map(|x| x.parse().unwrap());
        let n = fields.next().unwrap();
        let q = fields.next().unwrap();
        println!("{}", match kind.as_str() {
            "map" => map(n,q),
            "set" => set(n,q),
            "split-map" | "split-set" => split_off(n,q,fields.next().unwrap(),fields.next().unwrap(),kind == "split-map"),
            "recover" => recovered(n,q,fields.next().unwrap(),fields.next().unwrap(),visit_recover),
            "entry" => recovered(n,q,fields.next().unwrap(),fields.next().unwrap(),visit_entry),
            _ => unreachable!(),
        });
    }
}

#[cfg(vive_clock)]
#[no_mangle]
pub extern "C" fn run_replace(n: u64, mode: u64, out: &mut u64) -> bool {
    let scenario = mode % 8;
    let mut set = BTreeSet::new();
    let mut h = 7;
    for i in 0..n {
        let rank = if i % 2 == 0 { i / 2 } else { n - 1 - i / 2 };
        set.insert(Scheduled::new(rank, 100));
    }
    if scenario != 0 {
        for i in 0..n {
            let rank = match scenario {
                2 => n / 2,
                3 => n + i,
                4 if i % 2 == 1 => n + i,
                _ => (i * 2654435761 + 97) % n,
            };
            let candidate = Scheduled { rank, payload: Box::new(90000 + i) };
            if mode < 8 {
                let old = set.replace(candidate);
                fold(&mut h, u64::from(old.is_some()));
                if let Some(job) = old { job.finish(&mut h); }
            } else {
                let old = set.take(&candidate);
                fold(&mut h, u64::from(old.is_some()));
                if let Some(job) = old { job.finish(&mut h); }
                set.insert(candidate);
            }
        }
    }
    for job in set { job.finish(&mut h); }
    *out = h;
    true
}

fn words(n:u64, query:u64, shape:u64, reverse:u64)->u64 {
let mut low=BTreeMap::new(); for i in 0..n { let rank=2*match shape {0=>i,1=>n-1-i,_=>(31*i+17)%n}+1; assert!(low.insert(rank, rank+2_000_000).is_none()); }
let high=xatu_split_region(&mut low, &query); let groups=if reverse==0 {[low,high]} else {[high,low]}; let mut h=7;
for (i,group) in groups.into_iter().enumerate() { if i!=0 {fold(&mut h,0xfeed);} for (k,v) in group { fold(&mut h,k); fold(&mut h,v); } } h
}

#[no_mangle]
#[inline(never)]
fn xatu_split_region(low:&mut BTreeMap<u64, u64>, query:&u64)->BTreeMap<u64, u64> { low.split_off(query) }

#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_btree_work(n:u64,q:u64,shape:u64,reverse:u64,out:&mut u64)->bool { *out=words(n,q,shape,reverse); true }
