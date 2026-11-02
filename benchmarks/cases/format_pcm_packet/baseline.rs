mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_pcm_packet(align:u64,bits:u64,rate:u64,channels:u64,declared:u64,size:*mut u64)->bool {
    let valid=|v:u64| (1..=i32::MAX as u64).contains(&v);
    if !admit([out(size)]) || !valid(align) {return false}
    let bitrate=if valid(bits) && valid(rate) && valid(channels) && rate*channels<(i64::MAX as u64)/bits {bits*rate*channels} else {declared};
    let samples=if bitrate!=0 && bitrate<=i64::MAX as u64 {
        let target=(bitrate/80/align).clamp(1,i32::MAX as u64/align);
        1u64<<(63-target.leading_zeros())
    } else {(4096/align).max(1)};
    *size=samples*align; true
}
