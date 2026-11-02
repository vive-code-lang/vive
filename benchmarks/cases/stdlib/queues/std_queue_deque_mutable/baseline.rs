include!("src/stock.rs");
include!("region.rs");

#[no_mangle]
pub extern "C" fn bench_stock(n: u64, wrapped: u64, interior: u64, direction: u64, out: &mut u64) -> bool {
    *out = stock(n as usize, wrapped != 0, interior != 0, direction);
    true
}
