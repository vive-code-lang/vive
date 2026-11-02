// SPDX-License-Identifier: LGPL-2.1-or-later
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn samples(src:*const u8,n:usize,dst:*mut u8,bytes:usize,op:u64,a:usize,b:usize,c:usize,value:u64,out:&mut usize)->bool {
    let to=slice::from_raw_parts_mut(dst,bytes);
    match op {
        0=>{let Some(window)=to.get_mut(..n) else{return false};window.copy_from_slice(slice::from_raw_parts(src,n));*out=n;},
        1=>{if a>bytes || c>bytes-a || b>bytes || c>bytes-b{return false;}to.copy_within(a..a+c,b);*out=c;},
        2=>{if c>b || (b!=0 && a>bytes/b){return false;}
            if b!=0 {for plane in to.chunks_exact_mut(b).take(a) {plane[..c].fill(value as u8);}}
            *out=a*c;
        },
        _=>return false
    }
    true
}
