mod stock;
use std::mem::MaybeUninit;

#[no_mangle]
pub extern "C" fn stock_split(mid: u64, li: u64, ri: u64, selector: u64,
                             result: &mut MaybeUninit<u64>) -> bool {
    result.write(stock::observe(mid, li, ri, selector));
    true
}
