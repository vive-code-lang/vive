use std::collections::LinkedList;
use std::hint::black_box;

extern "C" {
    fn text_meter(active: u64, sample: u64) -> bool;
    fn vive_clear_region(n: u64, mode: u64, holes: u64, result: *mut u64) -> bool;
}

fn rust_clear(n: u64, mode: u64, holes: u64) -> u64 {
    let mut list = LinkedList::new();
    let fill = |list: &mut LinkedList<_>, start, end| {
        for i in start..end {
            let item = Box::new([i, i ^ 90]);
            if i & mode == 0 { list.push_back(item); } else { list.push_front(item); }
        }
    };
    fill(&mut list, 0, n);
    let mut h = n;
    let half = if holes == 0 { 0 } else { n / 2 };
    for i in 0..half {
        let item = if i & 1 == 0 { list.pop_front() } else { list.pop_back() }.unwrap();
        for word in *item { h = h.wrapping_mul(33).wrapping_add(word); }
    }
    fill(&mut list, n, n + half);
    black_box(&list);
    unsafe { text_meter(1, 0) };
    list.clear();
    unsafe { text_meter(0, h) };
    h.wrapping_mul(33).wrapping_add(list.is_empty() as u64)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let role = args.next().unwrap();
    let mut arg = || args.next().unwrap().parse().unwrap();
    let (n, mode, holes) = (arg(), arg(), arg());
    let result = if role == "rust" { rust_clear(n, mode, holes) } else {
        let mut value = 0;
        assert!(unsafe { vive_clear_region(n, mode, holes, &mut value) });
        value
    };
    println!("{result}");
}
