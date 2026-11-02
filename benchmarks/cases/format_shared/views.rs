#[derive(Clone, Copy)]
pub struct View { address: usize, size: usize, writable: bool }

pub fn read(p: *const u8, size: usize) -> View {
    View { address: p as usize, size, writable: false }
}
pub fn write(p: *mut u8, size: usize) -> View {
    View { address: p as usize, size, writable: true }
}
pub fn out(p: *mut u64) -> View { write(p.cast(), std::mem::size_of::<u64>()) }

pub fn admit<const N: usize>(views: [View; N]) -> bool {
    for (i, a) in views.iter().enumerate() {
        if a.size == 0 { continue; }
        if a.address == 0 || a.size - 1 > usize::MAX - a.address { return false; }
        for b in &views[..i] {
            if b.size != 0 && (a.writable || b.writable)
                && a.address <= b.address + (b.size - 1) && b.address <= a.address + (a.size - 1)
            { return false; }
        }
    }
    true
}

pub unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] {
    if n == 0 { &[] } else { std::slice::from_raw_parts(p, n) }
}
