// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
fn decode<const KIND:u8,const LANES:usize>(src:&[u8],row:&mut [u8],bpp:usize) {
    let step=if LANES==0 {bpp}else{LANES};
    let mut left=[0u8;8];
    let mut corner=[0u8;8];
    for (encoded,pixel) in src.chunks(step).zip(row.chunks_mut(step)){
        for lane in 0..pixel.len(){
            let (a,b,c)=(left[lane] as i32,pixel[lane] as i32,corner[lane] as i32);
            let prediction=match KIND {
                1=>a,3=>(a+b)/2,_=>{
                    let (da,db,dc)=((b-c).abs(),(a-c).abs(),(a+b-2*c).abs());
                    if da<=db && da<=dc {a} else if db<=dc {b} else {c}
                }
            };
            corner[lane]=pixel[lane];
            left[lane]=encoded[lane].wrapping_add(prediction as u8);
            pixel[lane]=left[lane];
        }
    }
}
fn dispatch<const K:u8>(src:&[u8],dst:&mut[u8],bpp:usize){
    match bpp {4=>decode::<K,4>(src,dst,bpp),8=>decode::<K,8>(src,dst,bpp),_=>decode::<K,0>(src,dst,bpp)}
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_png_adam7(ptr:*const u8,n:usize,out:*mut u8,cap:usize,kind:u64,bpp:u64,written:*mut u64)->bool {
    if !admitted([read(ptr,n),write(out,cap),result(written)]) || kind>4 || n<bpp as usize || cap<n ||
        !matches!(bpp,1|2|3|4|6|8) {return false;}
    let src=std::slice::from_raw_parts(ptr,n);
    let dst=std::slice::from_raw_parts_mut(out,n);
    match kind{
        0=>dst.copy_from_slice(src),1=>dispatch::<1>(src,dst,bpp as usize),
        2=>{for (o,&i) in dst.iter_mut().zip(src){*o=o.wrapping_add(i);}},
        3=>dispatch::<3>(src,dst,bpp as usize),_=>dispatch::<4>(src,dst,bpp as usize)
    }
    *written=n as u64;true
}
