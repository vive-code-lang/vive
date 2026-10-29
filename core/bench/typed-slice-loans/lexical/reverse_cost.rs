extern "C" { fn reverse_start(mark: u64) -> bool; fn reverse_stop(mark: u64) -> bool; }

fn reverse<T>(items: &mut [T], cut: usize, both: u64) -> bool {
    unsafe { reverse_start(both); }
    let split=items.split_at_mut_checked(cut);
    let admitted=split.is_some();
    if let Some((left,right))=split {
        left.reverse();
        if both!=0 { right.reverse(); }
    }
    unsafe { reverse_stop(both); }
    admitted
}

#[no_mangle]
pub extern "C" fn vive_reverse_words(n: u64, cut: u64, both: u64, out: &mut u64) -> bool {
    let mut cells: Vec<u64>=(1..=n).collect();
    if !reverse(&mut cells,cut as usize,both) { return false; }
    *out=cells.into_iter().rev().fold(7u64, |h,k| h.wrapping_mul(33).wrapping_add(k));
    true
}

#[no_mangle]
pub extern "C" fn vive_reverse_boxes(n: u64, cut: u64, both: u64, out: &mut u64) -> bool {
    let mut cells: Vec<Box<u64>>=(1..=n).map(Box::new).collect();
    if !reverse(&mut cells,cut as usize,both) { return false; }
    *out=cells.into_iter().rev().fold(7u64, |h,k| h.wrapping_mul(33).wrapping_add(*k));
    true
}
