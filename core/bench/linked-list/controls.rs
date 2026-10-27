use std::collections::LinkedList;

type Payload = Box<[u64]>;

fn fold(h: u64, data: &[u64]) -> u64 {
    h.wrapping_mul(33).wrapping_add(data[0]).wrapping_mul(33).wrapping_add(data[1])
}
fn fill(list: &mut LinkedList<Payload>, start: u64, end: u64, mode: u64) {
    for i in start..end {
        let data: Payload = Box::new([i, i ^ 90]);
        if i & mode == 0 { list.push_back(data); } else { list.push_front(data); }
    }
}
fn visit(h: &mut u64, data: &mut Payload) {
    *h = fold(*h, data);
    data[1] ^= 7;
}

#[no_mangle]
pub extern "C" fn run_list_ends(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut list = LinkedList::new();
    let mut h = 0;
    fill(&mut list, 0, n, mode);
    for i in 0..n/2 {
        let item = if i & 1 == 0 { list.pop_front() } else { list.pop_back() };
        let Some(data) = item else { return false; };
        h = fold(h, &data);
    }
    fill(&mut list, n, n+n/2, mode);
    if list.len() as u64 != n { return false; }
    if mode == 0 {
        for data in &mut list { visit(&mut h, data); }
    } else {
        for data in list.iter_mut().rev() { visit(&mut h, data); }
    }
    for i in 0..n {
        let item = if ((i & 1) ^ mode) == 0 { list.pop_front() } else { list.pop_back() };
        let Some(data) = item else { return false; };
        h = fold(h, &data);
    }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_list_transfer(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut list = LinkedList::new();
    let mut h = 0;
    fill(&mut list, 0, n, 0);
    let at = (if mode == 0 { n/4 } else { n-n/4 }) as usize;
    for _ in 0..3 {
        let mut suffix = list.split_off(at);
        suffix.append(&mut list);
        list = suffix;
        if let Some(data) = list.front() { h = fold(h, data); }
    }
    if list.len() as u64 != n { return false; }
    while let Some(data) = list.pop_front() { h = fold(h, &data); }
    *out = h;
    true
}

#[no_mangle]
pub extern "C" fn run_list_iterate(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut list = LinkedList::new();
    fill(&mut list, 0, n, 0);
    for _ in 0..n/4 {
        let value = list.pop_front().unwrap();
        list.push_back(value);
    }
    let mut h = 7u64;
    if (1..4).contains(&mode) {
        for _ in 0..if mode==1 { 1 } else { 16 } {
            let mut it = std::hint::black_box(&list).iter();
            let mut i=0;
            loop {
                let value = if mode==3 && i%2!=0 { it.next_back() } else { it.next() };
                let Some(data)=value else {break};
                h=fold(h,data).wrapping_mul(33).wrapping_add(it.len() as u64);
                i+=1;
            }
        }
    } else if mode>=4 {
        let mut it=std::hint::black_box(list).into_iter();
        for i in 0..if mode==4 { n } else { n/4 } {
            let data=if i%2==0 { it.next() } else { it.next_back() }.unwrap();
            h=fold(h,&data).wrapping_mul(33).wrapping_add(it.len() as u64);
        }
        if mode==6 {
            let mut rest: LinkedList<_>=it.collect();
            while let Some(data)=rest.pop_back() {
                h=fold(h,&data).wrapping_mul(33).wrapping_add(rest.len() as u64);
            }
        }
    } else { std::hint::black_box(&list); }
    *out=h;
    true
}
