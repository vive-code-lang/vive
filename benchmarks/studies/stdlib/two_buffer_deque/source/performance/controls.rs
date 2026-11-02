use std::collections::VecDeque;

#[cfg(perf_audit)]
mod audit {
    use std::alloc::{GlobalAlloc, Layout, System};
    extern "C" {
        pub fn perf_alloc(bytes: u64);
        pub fn perf_free(bytes: u64);
        pub fn perf_resize(old: u64, new: u64);
        pub fn perf_state(phase: u64, ca: u64, cb: u64, a: u64, b: u64);
        pub fn perf_drop(value: u64);
    }
    pub struct Allocator;
    unsafe impl GlobalAlloc for Allocator {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let p = System.alloc(layout);
            if !p.is_null() { perf_alloc(layout.size() as u64); }
            p
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            let p = System.alloc_zeroed(layout);
            if !p.is_null() { perf_alloc(layout.size() as u64); }
            p
        }
        unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
            perf_free(layout.size() as u64);
            System.dealloc(p, layout);
        }
        unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
            let next = System.realloc(p, layout, size);
            if !next.is_null() { perf_resize(layout.size() as u64, size as u64); }
            next
        }
    }
}
#[cfg(perf_audit)]
#[global_allocator]
static ALLOC: audit::Allocator = audit::Allocator;

fn state<T>(q: &VecDeque<T>, phase: u64) {
    #[cfg(perf_audit)]
    unsafe { audit::perf_state(phase, q.capacity() as u64, 0, q.len() as u64, 0); }
    #[cfg(not(perf_audit))]
    let _ = (q, phase);
}
fn released(value: u64) {
    #[cfg(perf_audit)]
    unsafe { audit::perf_drop(value); }
    #[cfg(not(perf_audit))]
    let _ = value;
}
fn fold(h: u64, x: u64) -> u64 { h.wrapping_mul(33).wrapping_add(x) }

trait Payload {
    fn make(x: u64) -> Self;
    fn observe(self, h: u64) -> u64;
    fn dispose(self);
}
impl Payload for u64 {
    fn make(x: u64) -> Self { x }
    fn observe(self, h: u64) -> u64 { fold(h, self) }
    fn dispose(self) {}
}
impl Payload for Box<[u64]> {
    fn make(x: u64) -> Self { Box::new([x, x ^ 90]) as Box<[u64]> }
    fn observe(self, h: u64) -> u64 {
        let h = fold(fold(h, self[0]), self[1]);
        released(self[0]);
        h
    }
    fn dispose(self) { released(self[0]); }
}

fn run<T: Payload>(n: u64, mode: u64, out: &mut u64) -> bool {
    let mut q = VecDeque::with_capacity(n.min(16) as usize);
    let (mut h, mut seen) = (0, 0);
    state(&q, 0);
    for i in 0..n {
        let item = T::make(i);
        state(&q, 1);
        if mode == 5 && i & 1 != 0 { q.push_front(item); } else { q.push_back(item); }
        state(&q, 2);
        let pushed = i + 1;
        let pops = match mode {
            1 if pushed & 255 == 0 => 256,
            2 if pushed > 1024 => 1,
            3 if pushed == n / 2 => n / 4,
            _ => 0,
        };
        for _ in 0..pops {
            state(&q, 3);
            let item = q.pop_front().unwrap();
            state(&q, 4);
            h = item.observe(h);
            seen += 1;
        }
    }
    if mode != 3 {
        loop {
            state(&q, 3);
            let item = if mode >= 4 && seen & 1 != 0 { q.pop_back() } else { q.pop_front() };
            state(&q, 4);
            match item { Some(x) => { h = x.observe(h); seen += 1; }, None => break }
        }
    }
    state(&q, 5);
    while let Some(item) = q.pop_front() { item.dispose(); }
    state(&q, 6);
    *out = fold(h, seen);
    true
}
#[no_mangle]
pub extern "C" fn run_words(n: u64, mode: u64, out: &mut u64) -> bool { run::<u64>(n, mode, out) }
#[no_mangle]
pub extern "C" fn run_owners(n: u64, mode: u64, out: &mut u64) -> bool { run::<Box<[u64]>>(n, mode, out) }
