use std::{cell::RefCell, io::{self, BufRead}, rc::Rc};

type Releases = Rc<RefCell<Vec<(usize, u64)>>>;
struct Ticket { ordinal: usize, payload: Box<u64>, releases: Releases }
impl Drop for Ticket {
    fn drop(&mut self) { self.releases.borrow_mut().push((self.ordinal, *self.payload)); }
}

fn run([n, first, end, a, b, c, d, kind, halt, deny]: [usize; 10]) -> (Option<usize>, usize, Vec<(usize, u64)>) {
    let releases = Releases::default();
    let mut attempts = 0;
    let mut allocate = || {
        let id = attempts;
        attempts += 1;
        (id != deny).then_some(id)
    };
    let mut data = Vec::with_capacity(n);
    let result = (|| {
        if n != 0 { allocate()?; }
        for i in 0..n {
            data.push(Ticket { ordinal: allocate()?, payload: Box::new((i & 1) as u64), releases: releases.clone() });
        }
        let mut spare = Ticket { ordinal: allocate()?, payload: Box::new(1), releases: releases.clone() };
        let mut calls = 0;
        let mut flip = |part: &mut [Ticket]| {
            calls += 1;
            part.reverse();
            if let Some(item) = part.first_mut() { std::mem::swap(item, &mut spare); }
            calls != halt
        };
        let child = if kind == 3 { Some(&mut data[..]) } else { data.get_mut(first..end) };
        let accepted = child.is_some_and(|part| match kind {
            0 | 3 => part.get_disjoint_mut([a..b, c..d]).is_ok_and(|[x,y]| flip(x) && flip(y)),
            1 => part.get_disjoint_mut([a..=b, c..=d]).is_ok_and(|[x,y]| flip(x) && flip(y)),
            2 => part.get_disjoint_mut([a,c]).is_ok_and(|[x,y]| flip(std::slice::from_mut(x)) && flip(std::slice::from_mut(y))),
            4 => part.split_first_mut().is_some_and(|(x, rest)| flip(std::slice::from_mut(x)) && flip(rest)),
            5 => part.split_last_mut().is_some_and(|(x, rest)| flip(std::slice::from_mut(x)) && flip(rest)),
            _ => unreachable!(),
        });
        drop(spare);
        Some(4*calls + if accepted { 1 } else { 2 })
    })();
    while let Some(item) = data.pop() { drop(item); }
    (result, attempts, releases.take())
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let (result, attempts, events) = run(args.try_into().unwrap());
        print!("{} {} {attempts}", usize::from(result.is_some()), result.unwrap_or(0));
        for (id, payload) in events { print!(" {id}:{payload}"); }
        println!();
    }
}
