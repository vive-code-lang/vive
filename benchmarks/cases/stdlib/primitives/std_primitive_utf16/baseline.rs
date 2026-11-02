use std::hint::black_box;

fn unit(i: usize,n: usize,shape: u64) -> u16 {
    let s = (i & 63) as u16;
    match shape {
        0 => 32+s,
        1 => 2048+s,
        2 => if i%2==0 { 55296+s } else { 56320+s },
        _ => if i+1==n { 55296+s } else { 32+s },
    }
}

#[no_mangle]
#[inline(never)]
pub fn xatu_decode_region(input: &[u16], lossy: bool) -> Option<String> {
    if lossy { Some(String::from_utf16_lossy(input)) } else { String::from_utf16(input).ok() }
}

#[no_mangle]
#[inline(never)]
pub fn xatu_encode_region(input: &str) -> u64 {
    input.encode_utf16().fold(1u64, |h,x|h.wrapping_mul(33).wrapping_add(u64::from(x)))
}

#[no_mangle]
pub unsafe extern "C" fn vive_utf16_work(n:u64,shape:u64,mode:u64,result:*mut u64)->bool {
    let n=n as usize;
    let input: Vec<_>=(0..n).map(|i|unit(i,n,shape)).collect();
    let answer=if mode==2 {
        let utf8=String::from_utf16_lossy(&input);
        xatu_encode_region(black_box(&utf8))
    } else {
        xatu_decode_region(black_box(&input),mode!=0).map_or(17,|s|s.bytes().fold(1u64,|h,x|h.wrapping_mul(33).wrapping_add(u64::from(x))))
    };
    *result=answer;true
}
