mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_base64_encode(src: *const u8, n: usize, dst: *mut u8, cap: usize,
                                            alphabet: *const u8, width: usize, used: *mut u64) -> bool {
    if !views::admit([views::read(src,n),views::write(dst,cap),views::read(alphabet,width),views::out(used)])
        || width < 64 || n.div_ceil(3) > cap/4 { return false; }
    let alphabet = views::bytes(alphabet,width);
    let output = std::slice::from_raw_parts_mut(dst,cap);
    for (input, out) in views::bytes(src,n).chunks(3).zip(output.chunks_exact_mut(4)) {
        let a = input[0]; let b = input.get(1).copied().unwrap_or(0); let c = input.get(2).copied().unwrap_or(0);
        out[0] = alphabet[usize::from(a>>2)]; out[1] = alphabet[usize::from((a&3)<<4 | b>>4)];
        out[2] = if input.len()>1 { alphabet[usize::from((b&15)<<2 | c>>6)] } else { b'=' };
        out[3] = if input.len()>2 { alphabet[usize::from(c&63)] } else { b'=' };
    }
    *used = (n.div_ceil(3)*4) as u64;
    true
}

#[no_mangle]
pub unsafe extern "C" fn rust_base64_decode(src: *const u8, n: usize, dst: *mut u8, cap: usize,
                                            table: *const u8, width: usize, consumed: *mut u64, written: *mut u64) -> bool {
    if !views::admit([views::read(src,n),views::write(dst,cap),views::read(table,width),
                      views::out(consumed),views::out(written)]) || width < 256 { return false; }
    let input = views::bytes(src,n); let table = views::bytes(table,width);
    let output = std::slice::from_raw_parts_mut(dst,cap);
    let (mut i, mut out) = (0,0);
    while n-i >= 4 && cap-out >= 3 {
        let digits = [table[input[i] as usize],table[input[i+1] as usize],table[input[i+2] as usize],table[input[i+3] as usize]];
        let [a,b,c,d] = digits;
        if a|b|c|d >= 64 { break; }
        output[out..out+3].copy_from_slice(&[a<<2|b>>4,b<<4|c>>2,c<<6|d]);
        i += 4; out += 3;
    }
    let (mut value,mut bits) = (0u32,0);
    while i < n && table[input[i] as usize] < 64 {
        value = value<<6 | u32::from(table[input[i] as usize]); i += 1; bits += 6;
        if bits >= 8 { bits -= 8; if out < cap { output[out] = (value>>bits) as u8; out += 1; } }
    }
    *consumed = i as u64; *written = out as u64;
    true
}
