// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[no_mangle]
pub unsafe extern "C" fn rust_audio_volume(plane: *mut u8, n: usize, gain: u64, written: &mut u64) -> bool {
    if n%2!=0 || gain>i32::MAX as u64 {return false;}
    for bytes in unsafe { std::slice::from_raw_parts_mut(plane,n) }.chunks_exact_mut(2) {
        let x=i16::from_le_bytes([bytes[0],bytes[1]]);
        let scaled=((i64::from(x)*gain as i64+128)>>8) as i32;
        bytes.copy_from_slice(&(scaled.clamp(-32768,32767) as i16).to_le_bytes());
    }
    *written=n as u64;
    true
}
