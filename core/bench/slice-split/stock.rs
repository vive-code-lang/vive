use std::cell::{Cell, RefCell};
use std::io::{self, BufRead};

fn run(n: usize, first: usize, amount: usize, kind: u64, limit: usize, walk: u64, pred: u64, stop: usize) {
    let data: Vec<_> = (0..n as u64).map(|v| Box::new([v, v ^ 90])).collect();
    let Some(src) = first.checked_add(amount).and_then(|end| data.get(first..end)) else {
        println!("0 0\n\n"); return;
    };
    let h = Cell::new(7u64);
    let calls = RefCell::new(Vec::new());
    let chunks = RefCell::new(Vec::new());
    let fold = |v| h.set(h.get().wrapping_mul(33).wrapping_add(v));
    let decision = |item: &Box<[u64; 2]>| {
        let id = item[0];
        assert_eq!(item[1], id ^ 90);
        let mut log = calls.borrow_mut();
        let i = log.len() as u64;
        log.push(id);
        fold(id+1);
        match pred { 0 => false, 1 => true, 2 => id%3==1, _ => (id+i)&3==0 }
    };
    let emit = |part: &[Box<[u64; 2]>]| {
        let offset = (part.as_ptr() as usize - data.as_ptr() as usize) / std::mem::size_of::<Box<[u64; 2]>>();
        chunks.borrow_mut().push((offset, part.len()));
        fold(999+part.len() as u64);
        for x in part { fold(x[0]+1); }
    };
    fn unlimited<'a>(mut it: impl DoubleEndedIterator<Item=&'a [Box<[u64; 2]>]>,
                     walk:u64, stop:usize, mut emit:impl FnMut(&'a [Box<[u64; 2]>])) {
        for i in 0..stop {
            let reverse = match walk { 1=>true, 2=>i%2==1, 3=>i%2==0, _=>false };
            let next = if reverse { it.next_back() } else { it.next() };
            let Some(chunk) = next else { break };
            emit(chunk);
        }
    }
    match kind {
        0 => unlimited(src.split(decision),walk,stop,emit),
        1 => unlimited(src.rsplit(decision),walk,stop,emit),
        2 => src.splitn(limit,decision).take(stop).for_each(emit),
        _ => src.rsplitn(limit,decision).take(stop).for_each(emit),
    }
    println!("1 {}", h.get());
    println!("{}",calls.borrow().iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    println!("{}",chunks.borrow().iter().map(|(off,len)|format!("{off},{len}")).collect::<Vec<_>>().join(" "));
}

fn main() {
    for line in io::stdin().lock().lines() {
        let a: Vec<u64> = line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        run(a[0] as usize,a[1] as usize,a[2] as usize,a[3],a[4] as usize,a[5],a[6],a[7] as usize);
    }
}
