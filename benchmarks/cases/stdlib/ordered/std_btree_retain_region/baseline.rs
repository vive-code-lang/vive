mod reference {
    include!("cost.rs");
}
include!("region.rs");

#[no_mangle]
pub extern "C" fn vive_bench_std_btree_retain_region(n: u64, mask: u64, kind: u64, result: &mut u64) -> bool {
    if kind == 0 {
        reference::vive_measure_map(n, mask, 0, result)
    } else {
        reference::vive_measure_set(n, mask, 0, result)
    }
}
