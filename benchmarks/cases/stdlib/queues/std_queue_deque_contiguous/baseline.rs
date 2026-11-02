include!("src/stock.rs");
include!("region.rs");

#[no_mangle]
pub extern "C" fn bench_stock(cap: u64, n: u64, front: u64, out: &mut u64) -> bool {
    *out = stock(cap as usize, n as usize, front as usize);
    true
}
