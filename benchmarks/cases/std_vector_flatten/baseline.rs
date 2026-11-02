mod historical {
    include!("measure.rs");
    pub(super) fn run(width: u64, n: usize) -> u64 {
        match width { 0 => measured::<0>(n), 1 => measured::<1>(n), 3 => measured::<3>(n), 8 => measured::<8>(n), _ => unreachable!() }
    }
}

#[no_mangle]
pub extern "C" fn bench_vector_flatten(width: u64, n: u64, out: &mut u64) -> bool {
    *out = historical::run(width, n as usize);
    true
}
