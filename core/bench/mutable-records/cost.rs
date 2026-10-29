use std::cmp::Ordering;

#[repr(C)]
struct Coeff { channel: u8, padding: [u8; 3], offset: u32 }

extern "C" { fn sort_offsets(a: *const Coeff, b: *const Coeff) -> i32; }

#[no_mangle]
pub unsafe extern "C" fn rust_record_sort(data: *mut u8, n: usize) {
    let table = unsafe { std::slice::from_raw_parts_mut(data.cast::<Coeff>(), n) };
    table.sort_unstable_by(|a,b| match unsafe { sort_offsets(a,b) } {
        x if x < 0 => Ordering::Less,
        0 => Ordering::Equal,
        _ => Ordering::Greater,
    });
}
