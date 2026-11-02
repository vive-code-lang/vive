mod generated;
fn split_compound<'a>(s:&'a str, delimiter:&str)->Option<(&'a str,&'a str)> {
    let i=generated::evaluate(s.as_bytes(),delimiter.as_bytes())? as usize;
    (i<s.len()).then(|| (&s[..i], &s[i+delimiter.len()..]))
}
#[no_mangle] pub unsafe extern "C" fn separator(s:*const u8,n:usize,p:*const u8,m:usize)->usize {
    let s=unsafe{std::str::from_utf8_unchecked(std::slice::from_raw_parts(s,n))};
    let p=unsafe{std::str::from_utf8_unchecked(std::slice::from_raw_parts(p,m))};
    split_compound(s,p).map_or(s.len(),|(l,_)|l.len())
}
