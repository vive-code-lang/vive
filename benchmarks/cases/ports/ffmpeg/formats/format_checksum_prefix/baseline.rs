// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[path="views.rs"]
mod views;

fn field(dst: &mut [u8], at: &mut usize, value: i64, width: usize) -> bool {
    let mut digits = [0_u8; 20];
    let mut start = digits.len();
    let mut magnitude = value.unsigned_abs();
    loop {
        start -= 1;
        digits[start] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 { break; }
    }
    let number = &digits[start..];
    let pad = width.saturating_sub(number.len() + usize::from(value < 0));
    let spaces = pad.min(dst.len() - *at);
    dst[*at..*at + spaces].fill(b' ');
    *at += spaces;
    if spaces != pad { return false; }
    if value < 0 {
        if *at == dst.len() { return false; }
        dst[*at] = b'-';
        *at += 1;
    }
    if number.len() > dst.len() - *at { return false; }
    dst[*at..*at + number.len()].copy_from_slice(number);
    *at += number.len();
    if dst.len() - *at < 2 { return false; }
    dst[*at..*at+2].copy_from_slice(b", ");
    *at += 2;
    true
}

#[no_mangle]
pub unsafe extern "C" fn rust_checksum_prefix(dst: *mut u8, capacity: usize, stream: u64, dts: u64,
                                               pts: u64, duration: u64, size: u64, written: *mut u64) -> bool {
    if !views::admit([views::write(dst,capacity),views::out(written)]) || capacity == 0 { return false; }
    let data = std::slice::from_raw_parts_mut(dst,capacity);
    let mut at = 0;
    if !field(data,&mut at,stream as i32 as i64,0) || !field(data,&mut at,dts as i64,10)
        || !field(data,&mut at,pts as i64,10) || !field(data,&mut at,duration as i64,8)
        || !field(data,&mut at,size as i32 as i64,8) { return false; }
    *written = at as u64;
    true
}
