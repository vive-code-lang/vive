#[allow(dead_code)]
mod stock {
    include!("stock.rs");
    pub(super) fn run(n: u64, mode: u64) -> u64 {
        let frame = if mode == 0 { [n, n, 0, 1, 2, 2, 0, 1, u64::MAX] }
                    else { [n, n.div_ceil(32), 0, 2, 2, 64, 1, 1, u64::MAX] };
        lifecycle(frame)
    }
}

#[no_mangle]
pub extern "C" fn rust_std_btree_algebra(n: u64, mode: u64, result: &mut u64) -> bool {
    if mode > 1 { return false; }
    *result = stock::run(n, mode);
    true
}
