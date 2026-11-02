mod published {
    include!("clone-source.rs");

    fn frame<T: Clone>(out: &mut [u64], n: usize, m: usize, first: usize, end: usize,
                       halt: usize, make: impl Fn(u64) -> T, tag: impl Fn(&T) -> u64) {
        let mut dest: Vec<T> = (0..n).map(|i| make(2000 + i as u64)).collect();
        let source: Vec<T> = (0..m).map(|i| make(1000 + i as u64)).collect();
        let matches = first <= end && end <= n && end - first == m;
        let visits = if matches { m.min(halt) } else { 0 };
        if visits != 0 { dest[first..first + visits].clone_from_slice(&source[..visits]); }
        out[0] = if !matches { 13 } else if visits < m { 17 } else { 11 };
        out[1] = visits as u64;
        for (slot, value) in out[2..].iter_mut().zip(dest.iter().chain(&source)) { *slot = tag(value); }
    }

    #[no_mangle]
    pub unsafe extern "C" fn bench_clone_frame(bytes: *mut u8, len: usize, n: usize, m: usize,
                                                first: usize, end: usize, halt: usize, mode: u64,
                                                result: &mut u64) -> bool {
        let out = std::slice::from_raw_parts_mut(bytes.cast::<u64>(), len / 8);
        match mode {
            0 => frame(out, n, m, first, end, halt, |x| x, |x| *x),
            1 => frame(out, n, m, first, end, halt, |x| Item::<true>(Box::new([x, x ^ 90])), |x| x.0[0]),
            _ => frame(out, n, m, first, end, halt, |x| Item::<false>(Box::new([x, x ^ 90])), |x| x.0[0]),
        }
        *result = out[0];
        true
    }
}
