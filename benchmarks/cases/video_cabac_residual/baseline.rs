// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
mod cabac {include!("cabac.rs");}
use ranges::{admitted,read,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_cabac_residual(src:*const u8,n:usize,table:*const u8,nt:usize,states:*mut u8,ns:usize,
    cursor:*mut u8,nr:usize,scan:*const u8,nscan:usize,factors:*const u8,nf:usize,coeff:*mut u8,nc:usize,
    order:*mut u8,no:usize,nnz:*mut u8,nz:usize,field:u64,wide:u64,group:u64,out:*mut u64)->bool{
    if !admitted([read(src,n),read(table,nt),write(states,ns),write(cursor,nr),read(scan,nscan),read(factors,nf),
                  write(coeff,nc),write(order,no),write(nnz,nz),result(out)])||
        field>1||wide>1||group>1||n<4||nt<1280||ns<1024||nr<12||nscan<16||nf<64||no<16||nz<120{return false;}
    let (span,blocks)=(32usize<<wide,if group!=0{4}else{1});
    if nc<span*blocks{return false;}
    let src=std::slice::from_raw_parts(src,n);let table=std::slice::from_raw_parts(table,nt);
    let scan=std::slice::from_raw_parts(scan,nscan);let factors=std::slice::from_raw_parts(factors,nf);
    let states=std::slice::from_raw_parts_mut(states,ns);let cursor=std::slice::from_raw_parts_mut(cursor,nr);
    let coeff=std::slice::from_raw_parts_mut(coeff,nc);let order=std::slice::from_raw_parts_mut(order,no);
    let nnz=std::slice::from_raw_parts_mut(nnz,nz);
    let mut count=0;
    for i in 0..blocks{
        let mut rc=cabac::Reader{src,table,states,low:cabac::load32(cursor),range:cabac::load32(&cursor[4..]),
                                 pos:cabac::load32(&cursor[8..])as usize};
        if !(256..=510).contains(&rc.range){return false;}
        let cell=12+i%2+(i/2)*8;
        let context=93+usize::from(nnz[cell-1]!=0)+2*usize::from(nnz[cell-8]!=0);
        let Some(c)=rc.block(scan,factors,&mut coeff[i*span..(i+1)*span],order,field!=0,wide!=0,context)else{return false};
        count=c;
        for (j,v) in [rc.low,rc.range,rc.pos as u32].iter().enumerate(){cursor[4*j..4*j+4].copy_from_slice(&v.to_le_bytes());}
        nnz[cell]=c as u8;
    }
    *out=if group!=0{4}else{count as u64};true
}
