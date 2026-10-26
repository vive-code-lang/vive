use std::cell::RefCell;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::os::fd::{AsRawFd, RawFd};

struct Cursor {
    file: File,
    remaining: u64,
}

#[derive(Default)]
struct Trace {
    opens: usize,
    destroys: usize,
    fail_open: usize,
    fail_destroy: usize,
    retain: bool,
    fds: Vec<RawFd>,
}

thread_local! { static TRACE: RefCell<Trace> = RefCell::default(); }

#[no_mangle]
unsafe extern "C" fn vf_open(start: u64, count: u64, out: *mut u64) -> bool {
    let refuse = TRACE.with(|state| {
        let mut s = state.borrow_mut();
        s.opens += 1;
        s.opens == s.fail_open
    });
    if refuse { return false; }
    let mut file = File::open(std::env::args_os().nth(1).unwrap()).unwrap();
    file.seek(SeekFrom::Start(start)).unwrap();
    TRACE.with(|s| s.borrow_mut().fds.push(file.as_raw_fd()));
    *out = Box::into_raw(Box::new(Cursor { file, remaining: count })) as usize as u64;
    true
}

#[no_mangle]
unsafe extern "C" fn vf_next(handle: u64, out: *mut u64) -> bool {
    let cursor = &mut *(handle as usize as *mut Cursor);
    let mut byte = [0];
    if cursor.remaining == 0 || cursor.file.read(&mut byte).unwrap() == 0 { return false; }
    cursor.remaining -= 1;
    *out = u64::from(byte[0]);
    true
}

unsafe fn release(handle: u64) {
    drop(Box::from_raw(handle as usize as *mut Cursor));
    TRACE.with(|s| s.borrow_mut().destroys += 1);
}

#[no_mangle]
unsafe extern "C" fn vf_destroy(handle: u64) -> bool {
    release(handle);
    TRACE.with(|s| { let s = s.borrow(); s.destroys != s.fail_destroy })
}

#[no_mangle]
unsafe extern "C" fn vf_try_destroy(handle: u64) -> bool {
    if TRACE.with(|s| s.borrow().retain) { return false; }
    release(handle);
    true
}

extern "C" {
    fn dup(fd: RawFd) -> RawFd;
    fn vive_walk_pair(a: u64, na: u64, b: u64, nb: u64, out: *mut u64) -> bool;
    fn vive_retry_close(start: u64, count: u64, out: *mut u64) -> bool;
}

fn dup_errno(fd: RawFd) -> Option<i32> {
    assert_eq!(unsafe { dup(fd) }, -1, "descriptor {fd} is still open");
    std::io::Error::last_os_error().raw_os_error()
}

fn case(trace: Trace, expected: Option<u64>, acquired: usize, run: impl FnOnce(*mut u64) -> bool) {
    const SENTINEL: u64 = 0xdecafbad;
    TRACE.with(|s| *s.borrow_mut() = trace);
    let mut out = SENTINEL;
    assert_eq!(run(&mut out), expected.is_some());
    assert_eq!(out, expected.unwrap_or(SENTINEL));
    TRACE.with(|s| {
        let s = s.borrow();
        assert_eq!((s.fds.len(), s.destroys), (acquired, acquired));
        if let [a, b] = s.fds.as_slice() { assert_ne!(a, b); }
        for fd in &s.fds {
            assert_eq!(dup_errno(*fd), dup_errno(-1));
        }
    });
}

fn main() {
    let pair = |out| unsafe { vive_walk_pair(0, 2, 2, 1, out) };
    let retry = |out| unsafe { vive_retry_close(2, 1, out) };
    case(Trace::default(), Some(71), 2, pair);
    case(Trace { fail_open: 1, ..Trace::default() }, None, 0, pair);
    case(Trace { fail_open: 2, ..Trace::default() }, None, 1, pair);
    case(Trace { fail_destroy: 1, ..Trace::default() }, None, 2, pair);
    case(Trace::default(), Some(11), 2, |out| unsafe { vive_walk_pair(4, 1, 0, 1, out) });
    case(Trace::default(), Some(0), 1, retry);
    case(Trace { retain: true, ..Trace::default() }, Some(37), 1, retry);
    case(Trace { retain: true, fail_destroy: 1, ..Trace::default() }, None, 1, retry);
    println!("8 real-file cases passed, including consuming and retaining close errors");
}
