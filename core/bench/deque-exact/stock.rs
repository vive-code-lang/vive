use std::{cell::RefCell, collections::VecDeque, io::{self, BufRead}};
thread_local! { static DROPS: RefCell<Vec<u64>> = RefCell::default(); }

struct Item(Box<[u64;2]>);
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|log| log.push(self.0[0])); }
}
fn item(i: usize) -> Item { Item(Box::new([i as u64,(i as u64)^90])) }

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();
        let [n,cap,pivot,extra,mode] = args[..] else { panic!() };
        DROPS.with_borrow_mut(Vec::clear);
        let mut q = VecDeque::with_capacity(cap);
        for i in (0..pivot).rev() { q.push_front(item(i)); }
        for i in pivot..n { q.push_back(item(i)); }
        let addresses: Vec<_> = q.iter().map(|item| item.0.as_ptr()).collect();
        let ok = q.try_reserve_exact(extra).is_ok();
        assert!(q.iter().zip(&addresses).all(|(item,&ptr)|item.0.as_ptr()==ptr));
        let after = q.capacity();
        let width = q.as_slices().0.len();
        if ok && n != 0 {
            match mode {
                0 => (),
                1 => { q.rotate_right(n/2); q.swap(0,n-1); }
                2 => { let x = q.remove(n/2).unwrap(); q.insert(0,x); }
                3 => { let mut tail = q.split_off(n/2); q.append(&mut tail); }
                4 => drop(q.drain(n/4..n-n/4)),
                _ => unreachable!(),
            }
        }
        let values: Vec<_> = q.iter().map(|x|x.0[0]).collect();
        while q.pop_back().is_some() {}
        print!("{} {after} {width}", (values.len()<<3) | if ok {1} else {3});
        for v in values { print!(" {v}"); }
        print!(" |");
        DROPS.with_borrow(|d| for v in d { print!(" {v}"); });
        println!();
    }
}
