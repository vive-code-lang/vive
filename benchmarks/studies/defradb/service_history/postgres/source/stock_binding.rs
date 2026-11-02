fn split_compound<'a>(s: &'a str, delimiter: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0;
    let bytes = s.as_bytes();
    let delim_bytes = delimiter.as_bytes();

    for i in 0..bytes.len() {
        if bytes[i] == b'(' {
            depth += 1;
        } else if bytes[i] == b')' {
            depth -= 1;
        } else if depth == 0
            && i + delim_bytes.len() <= bytes.len()
            && &bytes[i..i + delim_bytes.len()] == delim_bytes
        {
            return Some((&s[..i], &s[i + delim_bytes.len()..]));
        }
    }
    None
}

#[no_mangle] pub unsafe extern "C" fn separator(s:*const u8,n:usize,p:*const u8,m:usize)->usize {
    let s=unsafe{std::str::from_utf8_unchecked(std::slice::from_raw_parts(s,n))};
    let p=unsafe{std::str::from_utf8_unchecked(std::slice::from_raw_parts(p,m))};
    split_compound(s,p).map_or(s.len(),|(l,_)|l.len())
}
