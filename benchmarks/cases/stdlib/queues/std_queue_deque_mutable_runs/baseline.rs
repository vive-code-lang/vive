include!("src/stock.rs");
include!("region.rs");

#[no_mangle]
pub extern "C" fn bench_stock(n: u64, wrapped: u64, stride: u64, reverse: u64, out: &mut u64) -> bool {
    *out = stock(n as usize, wrapped != 0, stride as usize, reverse != 0);
    true
}
