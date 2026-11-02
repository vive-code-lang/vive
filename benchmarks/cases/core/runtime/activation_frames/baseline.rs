use std::ffi::c_void;
use std::ptr::{self, NonNull};
extern "C" {
    fn data_resize(old: *mut c_void, bytes: usize) -> *mut c_void;
    fn data_free(ptr: *mut c_void);
}
struct Buffer(NonNull<c_void>);
impl Buffer {
    fn new() -> Option<Self> {
        NonNull::new(unsafe { data_resize(ptr::null_mut(), size_of::<u64>()) }).map(Self)
    }
}
impl Drop for Buffer {
    fn drop(&mut self) {unsafe {data_free(self.0.as_ptr())};}
}
fn returned(level:u64, child: Option<u64>) -> Option<u64> {
    match child {
        Some(v) => Some(v.wrapping_add(if level & 1 == 1 {7} else {3})),
        None if level & 1 == 0 => Some(1000),
        None => None,
    }
}
fn recurse(depth:u64) -> Option<u64> {
    if depth==0 {return Some(5);}
    let _held=Buffer::new()?;
    returned(depth,recurse(depth-1))
}
fn iterative(depth:u64) -> Option<u64> {
    let mut frames=Vec::new();
    let mut level=depth;
    let mut result=Some(5);
    while level!=0 {
        let Some(held)=Buffer::new() else { result=None; break; };
        if frames.try_reserve(1).is_err() { result=returned(level,None); break; }
        frames.push(held);
        level-=1;
    }
    while let Some(held)=frames.pop() {
        drop(held);
        level+=1;
        result=returned(level,result);
    }
    result
}
fn publish(value:Option<u64>,out:&mut u64) -> bool {
    if let Some(v)=value { *out=v; true } else { false }
}
#[no_mangle]
pub extern "C" fn rust_direct(depth:u64,out:&mut u64) -> bool { publish(recurse(depth), out) }
#[no_mangle]
pub extern "C" fn rust_iterative(depth:u64,out:&mut u64) -> bool { publish(iterative(depth), out) }
