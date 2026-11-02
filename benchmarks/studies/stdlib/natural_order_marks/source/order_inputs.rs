pub fn value(i: usize, n: usize, shape: u64) -> u64 {
    match shape {
        0 => i as u64,
        1 => (n-i) as u64,
        2 => ((i*11939+17)%97) as u64,
        3 => {
            let x = i as u64;
            let x = (x ^ (x >> 30)).wrapping_mul(13_787_848_793_156_543_929);
            let x = (x ^ (x >> 27)).wrapping_mul(10_723_151_780_598_845_931);
            x ^ (x >> 31)
        }
        4 => i.min(n-i) as u64,
        5 => 17,
        _ => unreachable!(),
    }
}
