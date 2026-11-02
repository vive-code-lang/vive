// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod views { include!("views.rs"); }

#[no_mangle]
pub unsafe extern "C" fn rust_format_cvg_count(bytes: *const u8, length: usize, prior: u64, sum: u64,
                                                size: *mut u64, checksum: *mut u64, status: *mut u64) -> bool {
    if !views::admit([views::read(bytes, length), views::out(size), views::out(checksum), views::out(status)]) {
        return false;
    }
    let extent = prior.wrapping_add(length as u64);
    *size = extent;
    if extent > u32::MAX as u64 {
        *checksum = sum;
        *status = 0u64.wrapping_sub(1_094_995_529);
    } else {
        let data = if length == 0 { &[][..] } else { std::slice::from_raw_parts(bytes, length) };
        *checksum = data.iter().fold(sum as u32, |total, &v| total.wrapping_add(v as u32)) as u64;
        *status = 0;
    }
    true
}
