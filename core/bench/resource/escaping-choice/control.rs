use std::alloc::{GlobalAlloc, Layout, System};
use std::mem::{align_of, size_of};
use std::os::fd::{FromRawFd, IntoRawFd, OwnedFd};
use std::sync::atomic::{AtomicUsize, Ordering};

unsafe extern "C" {
    fn ec_open_file(tag: u64, fd: &mut u64) -> bool;
    fn ec_open_pair(tag: u64, send: &mut u64, recv: &mut u64) -> bool;
    fn ec_take_file(fd: u64, value: &mut u64) -> bool;
    fn ec_take_pair(send: u64, recv: u64, value: &mut u64) -> bool;
}

static ALLOCS: AtomicUsize = AtomicUsize::new(0);
struct Count;
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}
#[global_allocator]
static ALLOCATOR: Count = Count;

enum Choice<T> {
    File(T),
    Pair(T, T),
}

#[inline(never)]
fn produce(arm: u64, tag: u64) -> Choice<OwnedFd> {
    let (mut a, mut b) = (0, 0);
    unsafe {
        if arm == 0 {
            assert!(ec_open_file(tag, &mut a));
            Choice::File(OwnedFd::from_raw_fd(a as i32))
        } else {
            assert!(ec_open_pair(tag, &mut a, &mut b));
            Choice::Pair(OwnedFd::from_raw_fd(a as i32), OwnedFd::from_raw_fd(b as i32))
        }
    }
}

#[inline(never)]
fn consume(ch: Choice<OwnedFd>) -> u64 {
    let mut value = 0;
    unsafe {
        assert!(match ch {
            Choice::File(f) => ec_take_file(f.into_raw_fd() as u64, &mut value),
            Choice::Pair(a, b) => ec_take_pair(a.into_raw_fd() as u64, b.into_raw_fd() as u64, &mut value),
        });
    }
    value
}

#[no_mangle]
pub extern "C" fn vive_escape_two(a: u64, b: u64, x: u64, y: u64, out: &mut u64) -> bool {
    ALLOCS.store(0, Ordering::Relaxed);
    let left = produce(a, x);
    let right = produce(b, y);
    let tail = consume(right);
    *out = consume(left).wrapping_mul(257).wrapping_add(tail);
    true
}

#[no_mangle]
pub extern "C" fn ec_control_aux() -> usize { ALLOCS.load(Ordering::Relaxed) }

#[no_mangle]
pub extern "C" fn ec_control_layout(field: u32) -> usize {
    match field {
        0 => size_of::<Choice<OwnedFd>>(),
        1 => align_of::<Choice<OwnedFd>>(),
        _ => size_of::<Choice<u64>>(),
    }
}
