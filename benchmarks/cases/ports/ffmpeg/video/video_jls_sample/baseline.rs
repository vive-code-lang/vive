// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges {include!("ranges.rs");}
use ranges::{admitted,read,write,result};
extern "C" {
    fn ff_vive_jls_bits(job:u64,width:u64,out:*mut u64)->bool;
    fn ff_vive_jls_regular(job:u64,context:u64,bias:*mut u64,error:*mut u64)->bool;
    fn ff_vive_jls_interrupt(job:u64,exponent:u64,error:*mut u64)->bool;
}
fn exponent(index:u64)->u64 {match index {0..=15=>index/4,16..=23=>4+(index-16)/2,_=>index-16}}
fn gradient(delta:i32)->i32 {
    let q=match delta.abs() {0=>0,1..=2=>1,3..=6=>2,7..=20=>3,_=>4};
    delta.signum()*q
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_jls_sample(src:*const u8,n:usize,dst:*mut u8,cap:usize,
                                                job:u64,edge:u64,mut index:u64,next:*mut u64)->bool {
    if !admitted([read(src,n),write(dst,cap),result(next)]) || n!=cap || n==0 || n%3!=0 || index>31 || edge>0xffffff {return false;}
    let last=std::slice::from_raw_parts(src,n);
    let row=std::slice::from_raw_parts_mut(dst,cap);
    let rgb=|i| -> [i32;3] {std::array::from_fn(|c|last[i+c] as i32)};
    let mut left=rgb(0);
    let mut diagonal=std::array::from_fn::<_,3,_>(|c|((edge>>(8*c))&255) as i32);
    let mut i=0;
    while i<n {
        let mut above=rgb(i);
        let right=rgb((i+3).min(n-3));
        let context:[i32;3]=std::array::from_fn(|c|81*gradient(right[c]-above[c])+9*gradient(above[c]-diagonal[c])+gradient(diagonal[c]-left[c]));
        let mut pixel=[0i32;3];
        if context.iter().any(|&q|q!=0){
            for c in 0..3 {
                let (mut bias,mut error)=(0,0);
                if !ff_vive_jls_regular(job,context[c].unsigned_abs() as u64,&mut bias,&mut error){return false;}
                let sign=if context[c]<0 {-1} else {1};
                let (a,b)=(left[c],above[c]);
                let prediction=(a+b-diagonal[c]).clamp(a.min(b),a.max(b));
                pixel[c]=((prediction+sign*bias as i32).clamp(0,255)+sign*error as i32)&255;
            }
        }else{
            let room=(n-i)/3;
            let mut run=0;
            while run<room {
                let mut bit=0;
                if !ff_vive_jls_bits(job,1,&mut bit){return false;}
                let j=exponent(index);
                if bit==0 {
                    let mut tail=0;
                    if !ff_vive_jls_bits(job,j,&mut tail)||tail> (room-run) as u64 {return false;}
                    run+=tail as usize;break;
                }
                let step=1usize<<j;
                if step>room-run {run=room;break;}
                run+=step;index=(index+1).min(31);
            }
            let end=i+3*run;
            for p in row[i..end].chunks_exact_mut(3){p.copy_from_slice(&left.map(|v|v as u8));}
            i=end;
            if i==n {break;}
            above=rgb(i);
            for c in 0..3{
                let mut error=0;
                if !ff_vive_jls_interrupt(job,exponent(index),&mut error){return false;}
                pixel[c]=(above[c]+if above[c]<left[c] {-(error as i32)} else {error as i32})&255;
            }
            index=index.saturating_sub(1);
        }
        row[i..i+3].copy_from_slice(&pixel.map(|v|v as u8));
        diagonal=above;left=pixel;i+=3;
    }
    *next=index;
    true
}
