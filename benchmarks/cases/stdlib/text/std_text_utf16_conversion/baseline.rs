include!("text.rs");

#[no_mangle]
pub unsafe extern "C" fn vive_text_utf16_conversion(n: u64, shape: u64, mode: u64, out: *mut u64) -> bool {
    if mode >= u64::MAX-1 { return vive_text_elapsed(mode,out); }
    let input: Vec<u16> = (0..n).map(|i| {
        let base = match shape { 0 => 32, 1 => 2048, 2 if i%2==0 => 55296, 2 => 56320,
                                 _ if i+1==n => 55296, _ => 32 };
        (base+i%64) as u16
    }).collect();
    if mode==2 {
        let text = String::from_utf16_lossy(&input);
        mark(1);
        *out = text.encode_utf16().fold(1u64,|h,x| h.wrapping_mul(33).wrapping_add(u64::from(x)));
        mark(2);
    } else {
        mark(1);
        let text = if mode==0 { String::from_utf16(&input).ok() } else { Some(String::from_utf16_lossy(&input)) };
        mark(2);
        *out = text.map_or(17,|s|s.bytes().fold(1u64,|h,x|h.wrapping_mul(33).wrapping_add(u64::from(x))));
    }
    true
}
