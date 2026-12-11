extern "C" {
    fn slice_clock_elapsed(reset: u64, out: &mut u64) -> bool;
    fn slice_clock_begin(mark: u64) -> bool;
    fn slice_clock_end(mark: u64) -> bool;
}
#[cfg(owner)]
type Element = Box<[u64]>;
#[cfg(not(owner))]
type Element = u64;

#[cfg(owner)]
fn item(word: u64) -> Element { Box::new([word, word ^ 90]) }
#[cfg(not(owner))]
fn item(word: u64) -> Element { word }
#[cfg(owner)]
fn tag(item: &Element) -> u64 { item[0] }
#[cfg(not(owner))]
fn tag(item: &Element) -> u64 { *item }

fn bank(n: usize, base: u64, same: bool) -> Vec<Element> {
    (0..n as u64).map(|i| item(if same { (base + i) & 3 } else { base + i })).collect()
}
fn drain(values: Vec<Element>, start: u64) -> u64 {
    values.into_iter().rev().fold(start, |h, value| h.wrapping_mul(33).wrapping_add(tag(&value)))
}

#[no_mangle]
pub extern "C" fn vive_ranges(n: usize, m: usize, a: usize, b: usize, c: usize, d: usize,
                              mode: u64, same: u64, out: &mut u64) -> bool {
    if n == usize::MAX { return unsafe { slice_clock_elapsed(m as u64, out) }; }
    let mut left = bank(n, 0, same != 0);
    let mut right = bank(m, 32, same != 0);
    unsafe { slice_clock_begin(0); }
    let ok = if mode == 2 {
        #[cfg(owner)]
        { return false; }
        #[cfg(not(owner))]
        {
            let valid = a <= b && b <= n && c <= n && b-a <= n-c;
            if valid { left.copy_within(a..b, c); }
            valid
        }
    } else {
        let length = if mode == 0 { m } else { n };
        let valid = a <= b && b <= n && c <= d && d <= length && b-a == d-c
            && (mode == 0 || a == b || b <= c || d <= a);
        if valid && a != b {
            if mode == 0 {
                left[a..b].swap_with_slice(&mut right[c..d]);
            } else if b <= c {
                let (first, second) = left.split_at_mut(c);
                first[a..b].swap_with_slice(&mut second[..d-c]);
            } else {
                let (first, second) = left.split_at_mut(a);
                second[..b-a].swap_with_slice(&mut first[c..d]);
            }
        }
        valid
    };
    unsafe { slice_clock_end(0); }
    let h = drain(left, 231 + u64::from(ok));
    *out = drain(right, h.wrapping_mul(33).wrapping_add(999));
    true
}
