use std::cmp::Ordering;

#[cfg(owner)]
type Element = Box<[u64]>;
#[cfg(not(owner))]
type Element = u64;

#[cfg(owner)]
fn make(v: u64) -> Element { Box::from([v, v ^ 90]) }
#[cfg(not(owner))]
fn make(v: u64) -> Element { v }

pub struct Fixture(Vec<Element>);

#[no_mangle]
pub extern "C" fn state_make(n: u64, _mode: u64) -> *mut Fixture {
    let values = (0..n).map(|i| make(i.wrapping_mul(33).wrapping_add(7))).collect();
    Box::into_raw(Box::new(Fixture(values)))
}

fn digest(h: u64, v: &Element, pivot: &Element) -> u64 {
    let code = match v.cmp(pivot) {
        Ordering::Less => 0, Ordering::Equal => 1, Ordering::Greater => 2,
    };
    h.wrapping_mul(33).wrapping_add(code)
}

fn visit(data: &[Element], mode: u64) -> u64 {
    let mut h = 7;
    if data.is_empty() { return h; }
    let pivot = &data[data.len() / 2];
    if mode == 0 { return digest(h, &data[0], pivot); }

    let mut it = data.iter();
    if mode == 6 {
        let mut copy = it.clone();
        let held = copy.nth(data.len() / 4).unwrap();
        drop(copy);
        h = digest(h, held, pivot);
        return h.wrapping_mul(33).wrapping_add(it.as_slice().len() as u64);
    }
    if mode == 7 {
        assert!(it.nth(usize::MAX).is_none());
        return h.wrapping_mul(33).wrapping_add(it.as_slice().len() as u64);
    }

    let mut back = mode == 2 || mode == 5;
    let mixed = mode == 3;
    let stride = match mode { 4 => 3, 5 => 31, _ => 0 };
    loop {
        let next = match (stride, back) {
            (0, false) => it.next(), (0, true) => it.next_back(),
            (s, false) => it.nth(s), (s, true) => it.nth_back(s),
        };
        let Some(value) = next else { return h; };
        h = digest(h, value, pivot);
        back ^= mixed;
    }
}

#[no_mangle]
pub extern "C" fn state_query(s: &Fixture, mode: u64, result: &mut u64) -> bool {
    *result = visit(&s.0, mode);
    true
}

#[no_mangle]
pub unsafe extern "C" fn state_drop(s: *mut Fixture) {
    drop(Box::from_raw(s));
}
