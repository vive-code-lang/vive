fn split_slices(src: &[u64], tags: &mut [u64], values: &mut [u64], stop: usize) -> bool {
    let count = src.len().min(tags.len()).min(values.len()).min(stop);
    for ((&word, tag), value) in src[..count].iter().zip(&mut tags[..count]).zip(&mut values[..count]) {
        *tag = word >> 8;
        *value = word & 255;
    }
    if count < stop && count < src.len() && count < tags.len() {
        tags[count] = src[count] >> 8;
    }
    count == stop
}

#[no_mangle]
pub unsafe extern "C" fn split(src: *const u64, n: usize, tags: *mut u64, t: usize,
                               values: *mut u64, v: usize, stop: u64) -> bool {
    split_slices(std::slice::from_raw_parts(src, n), std::slice::from_raw_parts_mut(tags, t),
                 std::slice::from_raw_parts_mut(values, v), stop as usize)
}

#[no_mangle]
pub extern "C" fn run_split(n: u64, stop: u64, result: &mut u64) -> bool {
    let n = n as usize;
    let src: Vec<_> = (0..n).map(|i| (i as u64).wrapping_mul(1315423911)).collect();
    let mut tags = vec![0; n];
    let mut values = vec![0; n];
    let ok = split_slices(&src, &mut tags, &mut values, stop as usize);
    *result = tags.iter().zip(&values).fold(ok as u64, |a, (&t, &v)| {
        a.wrapping_mul(33).wrapping_add(t).wrapping_mul(33).wrapping_add(v)
    });
    true
}
