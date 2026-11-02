fn channel<const STEP: usize, const UNIT: usize>(input: &[u8], output: &mut [u8], component: usize) {
    for (pixel, out) in input.chunks_exact(STEP).zip(output.chunks_exact_mut(UNIT)) {
        let first = component*UNIT;
        out.copy_from_slice(&pixel[first..first+UNIT]);
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_extract(src: *const u8, n: usize, dst: *mut u8, cap: usize,
                                      count: usize, step: usize, unit: usize, component: usize) -> bool {
    if step == 0 || unit == 0 || component >= step/unit || count > n/step || count > cap/unit {
        return false;
    }
    let input = std::slice::from_raw_parts(src, count*step);
    let output = std::slice::from_raw_parts_mut(dst, count*unit);
    match (step,unit) {
        (2,1) => channel::<2,1>(input,output,component),
        (3,1) => channel::<3,1>(input,output,component),
        (4,1) => channel::<4,1>(input,output,component),
        (6,2) => channel::<6,2>(input,output,component),
        _ => return false,
    }
    true
}
