include!("views.rs");
extern "C" {
    fn vmqd_allocate(node: *mut u64) -> bool;
    fn vmqd_fill(node: u64, source: u64, error: *mut u64) -> bool;
    fn vmqd_cancel(node: u64) -> bool;
    fn vmqd_release(node: u64, next: *mut u64) -> bool;
    fn vmqd_link(first: u64, second: u64) -> bool;
    fn vmqd_take(node: u64, destination: u64, next: *mut u64) -> bool;
}

unsafe fn store(source: u64) -> Option<u64> {
    let mut node = 0;
    if !vmqd_allocate(&mut node) { return None; }
    if vmqd_fill(node, source, &mut 0) { return Some(node); }
    vmqd_cancel(node);
    None
}

#[no_mangle]
pub unsafe extern "C" fn rust_mkv_fifo(a: u64, b: u64, x: u64, y: u64, moved: *mut u64) -> bool {
    if !admit([out(moved)]) { return false; }
    let Some(first) = store(a) else { return false; };
    let mut next = 0;
    let Some(second) = store(b) else { vmqd_release(first, &mut next); return false; };
    vmqd_link(first, second);
    vmqd_take(first, x, &mut next);
    vmqd_take(next, y, &mut next);
    moved.write(2);
    true
}
