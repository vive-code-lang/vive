// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

const fn crc_table() -> [u32;256] {
    let mut table=[0;256];
    let mut i=0;
    while i<256 {
        let mut x=i as u32;
        let mut bit=0;
        while bit<8 {
            x=(x>>1)^((x&1).wrapping_neg()&0xedb88320);
            bit+=1;
        }
        table[i]=x;
        i+=1;
    }
    table
}
const TABLE: [u32;256]=crc_table();

#[cfg(vive_native_providers)]
extern "C" { fn vive_crc32_ieee_prefix(p: *const u8, n: usize, seed: u64, used: *mut u64, out: *mut u64) -> bool; }

#[no_mangle]
pub unsafe extern "C" fn rust_std_crc32(p: *const u8,n: usize,seed:u64,out:*mut u64)->bool {
    if !view::admitted(p as usize,n,out) { return false; }
    let data=if n==0 { &[] } else { std::slice::from_raw_parts(p,n) };
    let mut state=seed as u32;
    #[cfg(vive_native_providers)]
    let data={
        let mut used=0;
        let mut folded=0;
        if vive_crc32_ieee_prefix(p,n,seed,&mut used,&mut folded) {
            state=folded as u32;
            &data[used as usize..]
        } else { data }
    };
    for &b in data { state=(state>>8)^TABLE[((state as u8)^b) as usize]; }
    *out=state as u64;
    true
}
