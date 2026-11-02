// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mp3_fixed(src:*const u8,n:usize,dst:*mut u8,cap:usize,count:u64,written:*mut u64)->bool {
    if count>0x7fffffff || count>n as u64/2 || count>cap as u64/4 { return false; }
    for i in 0..count as usize {
        let sample=i16::from_le((src.add(2*i) as *const i16).read_unaligned());
        (dst.add(4*i) as *mut u32).write_unaligned((f32::from(sample)/32768.).to_bits().to_le());
    }
    *written=count*4;
    true
}
