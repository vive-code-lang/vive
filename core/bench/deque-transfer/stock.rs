use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self, BufRead};

thread_local! { static DROPS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) }; }

struct Held {
    tag: u64,
    data: Box<[u64; 2]>,
}

impl Drop for Held {
    fn drop(&mut self) { DROPS.with(|ds| ds.borrow_mut().push(self.tag)); }
}

fn fill(cap: usize, n: usize, front: usize, base: u64) -> VecDeque<Held> {
    let mut q = VecDeque::with_capacity(cap);
    for i in 0..n {
        let tag = base + i as u64;
        let item = Held { tag, data: Box::new([tag, tag ^ 90]) };
        if i < front { q.push_front(item); } else { q.push_back(item); }
    }
    q
}

fn mix(h: &mut u64, value: u64) { *h = h.wrapping_mul(33).wrapping_add(value); }

fn consume(mut q: VecDeque<Held>, h: &mut u64) {
    mix(h, q.len() as u64);
    while let Some(item) = q.pop_front() {
        mix(h, item.tag);
        mix(h, item.data[0]);
        mix(h, item.data[1]);
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let fields: Vec<usize> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let [cap,n,m,front_a,front_b,mode,arg]: [usize;7] = fields.try_into().unwrap();
        let mut a = fill(cap,n,front_a,0);
        let mut b = fill(m,m,front_b,100);
        let mut h = 7;
        match mode {
            0 => { a.append(&mut b); mix(&mut h,1); }
            1 => match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| a.split_off(arg))) {
                Ok(suffix) => { mix(&mut h,1); consume(suffix,&mut h); }
                Err(_) => mix(&mut h,0),
            },
            3 => { a.append(&mut b); b.push_back(a.pop_back().unwrap()); mix(&mut h, 1); }
            2 => mix(&mut h,a.try_reserve(arg).is_ok() as u64),
            4 => mix(&mut h,a.try_reserve_exact(arg).is_ok() as u64),
            _ => unreachable!(),
        }
        consume(b,&mut h);
        consume(a,&mut h);
        print!("{h}");
        DROPS.with(|ds| { for tag in ds.borrow_mut().drain(..) { print!(" {tag}"); } });
        println!();
    }
}
