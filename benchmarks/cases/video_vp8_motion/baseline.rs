// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
const TAPS:[[i32;6];8]=[
    [0,0,128,0,0,0],[0,-6,123,12,-1,0],[2,-11,108,36,-8,1],[0,-9,93,50,-6,0],
    [3,-16,77,77,-16,3],[0,-6,50,93,-9,0],[1,-8,36,108,-11,2],[0,-1,12,123,-6,0]
];
unsafe fn pass(mut src:*const u8,ss:isize,mut dst:*mut u8,ds:isize,w:usize,h:usize,step:isize,phase:usize,linear:bool){
    for y in 0..h{
        if phase==0{std::ptr::copy_nonoverlapping(src,dst,w);}
        else if linear{
            for x in 0..w{
                let p=src.add(x);
                *dst.add(x)=(((8-phase)*usize::from(*p)+phase*usize::from(*p.offset(step))+4)>>3)as u8;
            }
        }else{
            let t=&TAPS[phase];
            let k=if phase%2==0{0..6}else{1..5};
            for x in 0..w{
                let p=src.add(x);let mut total=64;
                for j in k.clone(){total+=t[j]*i32::from(*p.offset((j as isize-2)*step));}
                *dst.add(x)=(total>>7).clamp(0,255)as u8;
            }
        }
        if y+1<h{src=src.offset(ss);dst=dst.offset(ds);}
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_motion(src:*const u8,ns:usize,tmp:*mut u8,nt:usize,dst:*mut u8,nd:usize,
                                                side:u64,fx:u64,fy:u64,linear:u64,layout:u64,count:*mut u64)->bool{
    if !admitted([read(src,ns),write(tmp,nt),write(dst,nd),result(count)])||!matches!(side,4|8|16)||
        layout>3||fx>7||fy>7||linear>1||ns<1536||(nt as u64)<(side+5)*side||(nd as u64)<side*side{return false;}
    let w=side as usize;let ss=if layout&1==0{64}else{-64};let ds=if layout&2==0{w as isize}else{-(w as isize)};
    let src=src.add(if ss>0{260}else{1220});let dst=dst.add(if ds>0{0}else{w*(w-1)});
    if fy==0{pass(src,ss,dst,ds,w,w,1,fx as usize,linear==1);}
    else if fx==0{pass(src,ss,dst,ds,w,w,ss,fy as usize,linear==1);}
    else{
        let up=if linear==1{0}else{2-fy as usize%2};
        let down=if linear==1{1}else{up+1};
        pass(src.offset(-(up as isize)*ss),ss,tmp,w as isize,w,w+up+down,1,fx as usize,linear==1);
        pass(tmp.add(up*w),w as isize,dst,ds,w,w,w as isize,fy as usize,linear==1);
    }
    *count=side*side;true
}
