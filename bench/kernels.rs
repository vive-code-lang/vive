#![no_std]

use core::slice::{from_raw_parts, from_raw_parts_mut};

#[no_mangle]
pub unsafe extern "C" fn colang_affine(x: *mut u32, n: usize, mul: u32, add: u32) {
    affine(from_raw_parts_mut(x, n), mul, add);
}

fn affine(x: &mut [u32], mul: u32, add: u32) {
    for element in x {
        *element = element.wrapping_mul(mul).wrapping_add(add);
    }
}

#[no_mangle]
pub unsafe extern "C" fn colang_axpy(y: *mut u32, x: *const u32, n: usize, a: u32) {
    axpy(from_raw_parts_mut(y, n), from_raw_parts(x, n), a);
}

fn axpy(y: &mut [u32], x: &[u32], a: u32) {
    for (out, &input) in y.iter_mut().zip(x) {
        *out = out.wrapping_add(a.wrapping_mul(input));
    }
}
