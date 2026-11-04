#![crate_type="rlib"]
pub fn plain(a: &u64, b: &u64) -> u64 { a.wrapping_add(*b) }
#[inline]
pub fn hinted(a: &u64, b: &u64) -> u64 { a.wrapping_add(*b) }
pub fn generic<T: Copy + std::ops::Add<Output=T>>(a: T,b: T)->T { a+b }
#[no_mangle]
#[inline(never)]
pub extern "C" fn stable_ref(a: &u64,b: &u64)->u64 { a.wrapping_add(*b) }
