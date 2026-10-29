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

#[cfg(matched_owner)]
fn boxed(value: u64) -> Box<[u64]> {
    let mut cell = vec![0; 1 + (value as usize & 3)].into_boxed_slice();
    *cell.last_mut().unwrap() = value;
    cell
}
#[cfg(matched_owner)]
fn value(cell: Box<[u64]>) -> u64 { *cell.last().unwrap() }
#[cfg(matched_owner)]
const _: () = assert!(std::mem::size_of::<Box<[u64]>>() == 2 * std::mem::size_of::<usize>());

#[cfg(not(matched_owner))]
fn boxed(value: u64) -> Box<u64> { Box::new(value) }
#[cfg(not(matched_owner))]
fn value(cell: Box<u64>) -> u64 { *cell }

#[no_mangle]
pub extern "C" fn vive_reverse_boxes(n: u64, cut: u64, both: u64, out: &mut u64) -> bool {
    let mut cells: Vec<_>=(1..=n).map(boxed).collect();
    if !reverse(&mut cells,cut as usize,both) { return false; }
    *out=cells.into_iter().rev().fold(7u64, |h,k| h.wrapping_mul(33).wrapping_add(value(k)));
    true
}
