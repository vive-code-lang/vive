use std::alloc::{alloc, dealloc, Layout};
use std::ffi::c_void;
use std::sync::Mutex;

#[repr(align(64))]
pub struct Value {
    pub id: u64,
    pub payload: Box<u64>,
}

impl Value {
    pub fn new(id: u64) -> Self { Self { id, payload: Box::new(id ^ 90) } }
    pub fn original(&self) -> (u64, usize) {
        assert_eq!(*self.payload, self.id ^ 90);
        (self.id, &*self.payload as *const u64 as usize)
    }
}

struct State {
    attempts: usize,
    deny_next: bool,
    live: Vec<(usize, usize, usize)>,
    drops: Vec<(u64, usize)>,
}

static STATE: Mutex<State> = Mutex::new(State {
    attempts: 0, deny_next: false, live: Vec::new(), drops: Vec::new(),
});

pub fn begin() {
    let mut state = STATE.lock().unwrap();
    assert!(state.live.is_empty());
    state.attempts = 0;
    state.deny_next = false;
    state.drops.clear();
}

pub fn attempts() -> usize { STATE.lock().unwrap().attempts }
pub fn deny() { STATE.lock().unwrap().deny_next = true; }

pub fn finish(originals: &[(u64, usize)]) {
    let state = STATE.lock().unwrap();
    assert!(state.live.is_empty());
    assert!(state.drops.iter().eq(originals.iter().rev()));
}

impl Drop for Value {
    fn drop(&mut self) { STATE.lock().unwrap().drops.push(self.original()); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn vive_host_allocate(bytes: usize, align: usize) -> *mut c_void {
    assert_eq!(align, 64);
    assert!(bytes > 0 && bytes % align == 0);
    let mut state = STATE.lock().unwrap();
    state.attempts += 1;
    if std::mem::take(&mut state.deny_next) { return std::ptr::null_mut(); }
    let layout = Layout::from_size_align(bytes, align).unwrap();
    let p = unsafe { alloc(layout) };
    assert!(!p.is_null() && p as usize % align == 0);
    state.live.push((p as usize, bytes, align));
    p.cast()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn vive_host_deallocate(p: *mut c_void, bytes: usize, align: usize) {
    let mut state = STATE.lock().unwrap();
    let i = state.live.iter().position(|entry| *entry == (p as usize, bytes, align)).unwrap();
    state.live.swap_remove(i);
    unsafe { dealloc(p.cast(), Layout::from_size_align(bytes, align).unwrap()); }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn vive_drop_shrink_value(p: *mut c_void) {
    unsafe { std::ptr::drop_in_place(p.cast::<Value>()); }
}

#[used]
#[unsafe(link_section = ".vive_host_geometry")]
pub static GEOMETRY: [u64; 2] = [std::mem::size_of::<Value>() as u64, std::mem::align_of::<Value>() as u64];
