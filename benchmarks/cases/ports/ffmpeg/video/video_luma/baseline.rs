// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod range { include!("ranges.rs"); }
use range::{admitted, read, write, result};
#[inline] fn tap(v: [i32;6]) -> i32 { v[0]+v[5]-5*(v[1]+v[4])+20*(v[2]+v[3]) }
unsafe fn predict<const U:usize>(base:*const u8, stride:isize, dst:&mut [u8], temp:*mut u8, side:usize, bits:u64, fx:u64, fy:u64){
    let pixel=|x:isize,y:isize| { let p=base.offset(x*U as isize+y*stride);
        if U==1 { i32::from(*p) } else { i32::from(u16::from_le_bytes([*p,*p.add(1)])) } };
    let raw=|x:isize,y:isize,dx:isize,dy:isize| tap(std::array::from_fn(|k| pixel(x+(k as isize-2)*dx,y+(k as isize-2)*dy)));
    let clip=|v:i32,s:i32| ((v+(1<<(s-1)))>>s).clamp(0,(1<<bits)-1);
    let half=|x,y,dx,dy| clip(raw(x,y,dx,dy),5);
    let center=fx!=0 && fy!=0 && (fx==2 || fy==2);
    if center {
        for i in 0..side*(side+5) {
            let v=raw((i%side) as isize,(i/side) as isize-2,1,0);
            temp.add(i*4).cast::<i32>().write_unaligned(v.to_le());
        }
    }
    let avg=|a,b| (a+b+1)>>1;
    for (i,out) in dst.chunks_exact_mut(U).enumerate() {
        let (x,y)=((i%side) as isize,(i/side) as isize);
        let v=match (fx,fy) {
            (0,0)=>pixel(x,y),
            (_,0)|(0,_)=>{let dx=(fx!=0) as isize; let dy=(fy!=0) as isize; let f=fx+fy; let h=half(x,y,dx,dy);
                if f==2 {h} else {let far=(f==3) as isize;avg(h,pixel(x+dx*far,y+dy*far))}},
            _ if center=>{let sums=std::array::from_fn(|k| i32::from_le(temp.add(4*(i+k*side)).cast::<i32>().read_unaligned()));
                let h=clip(tap(sums),10);
                if fx!=2 {avg(h,half(x+(fx==3) as isize,y,0,1))} else if fy!=2 {avg(h,half(x,y+(fy==3) as isize,1,0))} else {h}},
            _=>avg(half(x,y+(fy==3) as isize,1,0),half(x+(fx==3) as isize,y,0,1))
        };
        out[0]=v as u8; if U==2 {out[1]=(v>>8) as u8;}
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_luma(src:*const u8,n:usize,dst:*mut u8,cap:usize,scratch:*mut u8,sn:usize,
    stride:u64,depth:u64,side:u64,x:u64,y:u64,written:*mut u64)->bool {
    if !admitted([read(src,n),write(dst,cap),write(scratch,sn),result(written)]) || !matches!(depth,8|9|10|12|14)
        || !matches!(side,4|8|16) || x>3 || y>3 {return false;}
    let side=side as usize; let u=if depth==8 {1} else {2};
    let cols=(side+if x!=0{5}else{0})*u; let rows=side+if y!=0{5}else{0};
    let pitch=(stride as i64).unsigned_abs() as usize; let len=side*side*u;
    if n<cols || pitch>(n-cols)/(rows-1) || cap<len || (x!=0 && y!=0 && (x==2||y==2) && sn<4*side*(side+5)) {return false;}
    let top=if y!=0 {2} else {0}; let origin=src.add(pitch*(if stride>>63!=0 {rows-1-top} else {top})+if x!=0{2*u}else{0});
    let out=std::slice::from_raw_parts_mut(dst,len);
    if u==1 {predict::<1>(origin,stride as isize,out,scratch,side,depth,x,y);}
    else {predict::<2>(origin,stride as isize,out,scratch,side,depth,x,y);}
    written.write((side*side) as u64); true
}
