include!("src/stock.rs");

#[no_mangle]
pub extern "C" fn bench_heap_edit(n: u64, mode: u64, out: &mut u64) -> bool {
    *out = run(n, if mode == 5 { 0 } else { n }, mode, 7);
    true
}
