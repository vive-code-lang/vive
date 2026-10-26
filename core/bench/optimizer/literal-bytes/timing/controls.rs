use std::slice;

fn valid(p: usize,n: usize) -> bool {
    n==0 || p!=0 && n-1 <= usize::MAX-p
}
fn overlap(a: usize,n: usize,b: usize,m: usize) -> bool {
    n!=0 && m!=0 && if a<=b { b-a<n } else { a-b<m }
}
fn admitted(p: usize,n: usize,out: usize) -> bool {
    valid(p,n) && valid(out,8) && !overlap(p,n,out,8)
}

#[cfg(wav)]
#[no_mangle]
pub unsafe extern "C" fn vive_entry(p: *const u8,n: usize,out: *mut u64) -> bool {
    if !admitted(p as usize,n,out as usize) || n<12 { return false }
    let h=slice::from_raw_parts(p,12);
    if &h[..4]!=b"RIFF" || &h[8..]!=b"WAVE" { return false }
    let size=u32::from_le_bytes(h[4..8].try_into().unwrap());
    if size<12 { return false }
    *out=if size==u32::MAX { u64::MAX } else { (size-4) as u64 };
    true
}
#[cfg(png)]
const CRC: [u32;256]={
    let mut table=[0;256]; let mut i=0;
    while i<256 {
        let mut v=i as u32; let mut j=0;
        while j<8 { v=(v>>1)^((0u32.wrapping_sub(v&1))&0xedb88320); j+=1; }
        table[i]=v; i+=1;
    }
    table
};
#[cfg(png)]
#[no_mangle]
pub unsafe extern "C" fn vive_entry(p: *const u8,n: usize,width: *mut u64,height: *mut u64) -> bool {
    if !admitted(p as usize,n,width as usize) || !valid(height as usize,8) ||
        overlap(p as usize,n,height as usize,8) || overlap(width as usize,8,height as usize,8) || n<33 { return false }
    let h=slice::from_raw_parts(p,33);
    let word=|i| u32::from_be_bytes(h[i..i+4].try_into().unwrap());
    if &h[..8]!=b"\x89PNG\r\n\x1a\n" || word(8)!=13 || &h[12..16]!=b"IHDR" { return false }
    let c=h[12..29].iter().fold(u32::MAX,|v,&b| CRC[((v^b as u32)&255) as usize]^(v>>8));
    if !c!=word(29) { return false }
    let w=word(16) as u64; let v=word(20) as u64;
    if w==0 || v==0 || w>0x7fffffff || v>0x7fffffff || w*v>0x4000000 ||
        h[24]!=8 || !matches!(h[25],2|6) || h[26]!=0 || h[27]!=0 || h[28]>1 { return false }
    *width=w; *height=v; true
}
#[cfg(md5)]
#[no_mangle]
pub unsafe extern "C" fn vive_entry(p: *mut u8,n: usize,out: *mut u64) -> bool {
    if !admitted(p as usize,n,out as usize) || n<88 { return false }
    let h=slice::from_raw_parts_mut(p,88);
    h[..16].copy_from_slice(&[1,35,69,103,137,171,205,239,254,220,186,152,118,84,50,16]);
    h[16..].fill(0); *out=88; true
}
