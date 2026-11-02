include!("historical.rs");
extern "C" { fn slice_clock_elapsed(reset: u64, out: &mut u64) -> bool; }
#[no_mangle]
pub extern "C" fn vive_rotate_case(n: u64, outer: u64, amount: u64, right: u64, out: &mut u64) -> bool {
    if n == u64::MAX { return unsafe { slice_clock_elapsed(outer, out) }; }
    #[cfg(owner)] {
        let mut cells: Vec<Box<[u64]>> = (1..=n).map(|i| Box::from([i])).collect();
        stock(&mut cells, outer as usize, amount as usize, right != 0);
        *out = digest(cells.into_iter().rev().map(|c| c[0]));
    }
    #[cfg(not(owner))] {
        let mut cells: Vec<_> = (1..=n).collect();
        stock(&mut cells, outer as usize, amount as usize, right != 0);
        *out = digest(cells.into_iter().rev());
    }
    true
}
