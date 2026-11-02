// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
extern "C" {fn memchr(ptr:*const u8,value:i32,len:usize)->*const u8;}
#[no_mangle]
pub unsafe extern "C" fn rust_video_jpeg_scan(ptr:*const u8,n:usize,out_ptr:*mut u8,cap:usize,ls:u64,
                                               used:*mut u64,written:*mut u64)->bool {
    if !admitted([read(ptr,n),write(out_ptr,cap),result(used),result(written)]) ||
        cap<64 || n>cap-64 || ls>1 {return false;}
    let src=if n==0 {&[]} else {std::slice::from_raw_parts(ptr,n)};
    let dst=std::slice::from_raw_parts_mut(out_ptr,cap);
    let (mut pos,mut out,mut carry,mut pending)=(0usize,0usize,0u32,0u32);
    while pos<n{
        let p=memchr(ptr.add(pos),255,n-pos);
        let hit=if p.is_null(){n}else{p.offset_from(ptr) as usize};
        let end=if hit+1>=n {n} else {hit};
        let span=&src[pos..end];
        if pending==0{
            dst[out..out+span.len()].copy_from_slice(span);
            out+=span.len();
        }else{
            for &b in span{
                dst[out]=((carry<<(8-pending))|(u32::from(b)>>pending)) as u8;
                carry=u32::from(b)&((1<<pending)-1);out+=1;
            }
        }
        pos=end;
        if pos==n {break;}
        pos+=1;
        while pos+1<n && src[pos]==255 {pos+=1;}
        let tag=src[pos];pos+=1;
        if (ls==0 && tag==0)||(ls==1 && tag<128){
            if ls==0 {dst[out]=255;out+=1;continue;}
            carry=(carry<<15)|0x7f80|u32::from(tag);pending+=15;
            while pending>=8 {pending-=8;dst[out]=(carry>>pending) as u8;out+=1;}
            carry&=(1<<pending)-1;
        }else{
            if !(208..=215).contains(&tag){pos-=2;}
            break;
        }
    }
    if pending>0 {dst[out]=(carry<<(8-pending)) as u8;out+=1;}
    dst[out..out+64].fill(0);
    *used=pos as u64;*written=out as u64;
    true
}
