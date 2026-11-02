// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_format_vp9_picture(bytes: *const u8, size: usize,
                                                  profile: *mut u64, key: *mut u64) -> bool {
    if !views::admit([views::read(bytes, size), views::out(profile), views::out(key)])
        || !(1..=268_435_391).contains(&size) {
        return false;
    }
    let header = *bytes;
    let value = ((header >> 5) & 1) | ((header >> 3) & 2);
    if value == 3 && header & 8 != 0 { return false; }
    *profile = value as u64;
    let flags = if value == 3 { 6 } else { 12 };
    *key = u64::from(header & flags == 0);
    true
}
