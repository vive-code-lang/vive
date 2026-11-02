// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;

#[no_mangle]
pub unsafe extern "C" fn rust_db_cbor_head(major: u64, value: u64, output: *mut u8,
                                           capacity: usize, written: *mut u64) -> bool {
    if !byte_abi::with_result(output, capacity, written) || major > 6 {
        return false;
    }
    let (tag, width) = match value {
        0..=23 => (value as u8, 0),
        24..=255 => (24, 1),
        256..=65535 => (25, 2),
        65536..=0xffff_ffff => (26, 4),
        _ => (27, 8),
    };
    if capacity <= width { return false }
    *output = ((major as u8) << 5) | tag;
    let bytes = value.to_be_bytes();
    std::ptr::copy_nonoverlapping(bytes.as_ptr().add(8 - width), output.add(1), width);
    *written = width as u64 + 1;
    true
}
