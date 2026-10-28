use std::collections::VecDeque;

fn fill<T>(q: &mut VecDeque<T>, count: usize, base: usize, front: usize, make: &impl Fn(u64) -> T) {
    for i in 0..count {
        let tag = ((base+i) as u64).wrapping_mul(2654435761).wrapping_add(97);
        if i < front { q.push_front(make(tag)); } else { q.push_back(make(tag)); }
    }
}

fn lifecycle<T>(n: usize, mode: u64, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) -> u64 {
    let (a_cap,a_n,b_cap,b_n) = match mode {
        1..=3 => (if mode == 2 { n } else { n/2 }, n/2, n-n/2, n-n/2),
        4 => (n/8, n/8, n, n-n/8),
        8 => (n/2, n/2-n/8, 0, 0),
        9 => (0, n, 0, 0),
        _ => (n, n, 0, 0),
    };
    let mut a = VecDeque::with_capacity(a_cap);
    fill(&mut a, a_n, 0, a_n/4, &make);
    let mut b = VecDeque::with_capacity(b_cap);
    fill(&mut b, b_n, a_n, b_n-b_n/4, &make);
    match mode {
        2..=4 => a.append(&mut b),
        5..=7 => {
            let at = match mode { 5 => n/2, 6 => 0, _ => n };
            b = a.split_off(at);
        }
        8 => {
            a.reserve(n-a_n);
            fill(&mut a, n-a_n, a_n, 0, &make);
        }
        _ => {}
    }
    let mut h = 7u64;
    for q in [&mut b,&mut a] {
        h = h.wrapping_mul(33).wrapping_add(q.len() as u64);
        while let Some(item) = q.pop_front() {
            h = h.wrapping_mul(33).wrapping_add(tag(&item));
        }
    }
    h
}

#[no_mangle]
pub extern "C" fn run_ring_word(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize,mode,|tag| tag,|tag| *tag);
    true
}

#[no_mangle]
pub extern "C" fn run_ring_owner(n: u64, mode: u64, result: &mut u64) -> bool {
    *result = lifecycle(n as usize,mode,|tag| Box::new([tag,tag^90]),|item| item[0]);
    true
}
