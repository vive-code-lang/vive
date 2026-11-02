// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;
mod span_admission;
#[no_mangle]
pub unsafe extern "C" fn rust_std_primitive_span_results(src: *const u8,s: usize,dst: *mut u8,d: usize,
    channels: u64,rate: u64,_bps: u64,block: u64,pcm: *mut u64,consumed: *mut u64) -> bool {
    if !span_admission::admits([(src,s)],[(dst.cast(),d),(pcm.cast(),8),(consumed.cast(),8)]) { return false }
    if d!=0 {
        let Ok(byte)=u8::try_from(channels) else {return false};
        *dst=byte;
    }
    if rate<=1 { return false }
    *pcm=0x100000001;
    *consumed=block.wrapping_add(0x200000002);
    true
}
