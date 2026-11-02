include!("src/stock.rs");
include!("region.rs");

#[no_mangle]
pub extern "C" fn bench_stock(n: u64, mode: u64, holes: u64, out: &mut u64) -> bool {
    *out = rust_clear(n, mode, holes);
    true
}
