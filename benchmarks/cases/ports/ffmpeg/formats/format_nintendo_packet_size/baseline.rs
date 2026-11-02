// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod views { include!("views.rs"); }

#[no_mangle]
pub unsafe extern "C" fn rust_format_nintendo_packet_size(width: u64, channels: u64, total: *mut u64,
                                                          audio: *mut u64, tables: *mut u64, histories: *mut u64) -> bool {
    if !views::admit([views::out(total), views::out(audio), views::out(tables), views::out(histories)]) ||
       !(1..=256).contains(&channels) || width > 2_147_483_611 { return false; }
    let size = 8 + channels * (width + 36);
    if size > i32::MAX as u64 { return false; }
    *total = size;
    *audio = width * channels;
    *tables = channels * 32;
    *histories = channels * 4;
    true
}
