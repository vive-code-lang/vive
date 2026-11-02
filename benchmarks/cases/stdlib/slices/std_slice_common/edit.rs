include!("historical.rs");
extern "C" { fn slice_clock_elapsed(reset: u64, result: &mut u64) -> bool; }
#[no_mangle]
pub extern "C" fn vive_mutation(n: u64, cut: u64, direction: u64, out: &mut u64) -> bool {
    if n == u64::MAX { return unsafe { slice_clock_elapsed(cut, out) }; }
    #[cfg(owner)] {
        let mut data: Vec<Box<[u64]>> = (1..=n).map(|word| Box::from([word])).collect();
        stock(&mut data, cut as usize, direction, |value, increment| value[0] += increment);
        *out = data.into_iter().rev().fold(7, |h, item| fold(h, item[0]));
    }
    #[cfg(not(owner))] {
        let mut data: Vec<_> = (1..=n).collect();
        stock(&mut data, cut as usize, direction, |value, increment| *value += increment);
        *out = data.into_iter().rev().fold(7, fold);
    }
    true
}
