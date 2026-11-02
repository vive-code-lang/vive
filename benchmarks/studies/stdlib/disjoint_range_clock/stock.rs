extern "C" {
    fn rotation_meter(active: u64) -> bool;
    fn range_clock_shift(i: u64, offset: *mut u64) -> bool;
}

#[no_mangle]
pub extern "C" fn stock_ranges(n: usize, a: usize, b: usize, c: usize, d: usize,
                                nested: usize, loops: u64) -> u64 {
    let mut data: Vec<u64> = (0..n as u64).map(|i| i * 5 + 11).collect();
    let mut visits: u64 = 0;
    unsafe { rotation_meter(1) };
    for i in 0..loops {
        let mut offset = 0;
        assert!(unsafe { range_clock_shift(i, &mut offset) });
        let k = offset as usize;
        let parent = if nested == 0 { &mut data[..] } else { &mut data[1..n-1] };
        if let Ok([left,right]) = parent.get_disjoint_mut([a+k..b+k, c+k..d+k]) {
            left.reverse();
            right.reverse();
            visits += 2;
        }
    }
    unsafe { rotation_meter(0) };
    data.iter().rev().fold(visits, |h,x| h.wrapping_mul(33).wrapping_add(*x))
}
