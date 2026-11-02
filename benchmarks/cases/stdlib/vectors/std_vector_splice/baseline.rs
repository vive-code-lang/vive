mod historical {
    include!("measure.rs");
    pub(super) fn run(n: u64, first: usize, end: usize, added: u64) -> u64 { stock(n, first, end, added) }
}

#[no_mangle]
pub extern "C" fn bench_vector_splice(n: u64, first: u64, end: u64, added: u64, out: &mut u64) -> bool {
    if first > end || end > n { return false; }
    *out = historical::run(n, first as usize, end as usize, added);
    true
}
