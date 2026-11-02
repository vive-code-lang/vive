// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}use ranges::{admitted,write,result};
#[no_mangle]
pub unsafe extern "C" fn rust_video_jls_parameters(dst:*mut u8,nd:usize,depth:u64,near:u64,all:u64,maximum:u64,first:u64,second:u64,third:u64,period:u64,count:*mut u64)->bool{
    if !admitted([write(dst,nd),result(count)])||nd<44||!(2..=16).contains(&depth)||near>255||all>1||
        maximum>65535||first>65535||second>65535||third>65535||period>65535{return false;}
    let m=if all!=0||maximum==0{(1<<depth)-1}else{maximum};
    let factor=if m>=128{(m.min(4095)+128)/256}else{256/(m+1)};
    let threshold=|given:u64,basic:u64,base:u64,slope:u64,lower:u64|{
        if all==0&&given!=0{return given;}
        let v=if m>=128{(basic-base)*factor+base+slope*near}else{base.max(basic/factor+slope*near)};
        if (lower..=m).contains(&v){v}else{lower}
    };
    let a=threshold(first,3,2,3,near+1);let b=threshold(second,7,3,5,a);let c=threshold(third,21,4,7,b);
    let step=2*near+1;let q=(m+step-1)/step;let qbpp=u64::from(64-q.leading_zeros());let bpp=u64::from(64-m.leading_zeros()).max(2);
    let values=[m,a,b,c,if all!=0||period==0{64}else{period},step,q+1,qbpp,bpp,2*(bpp+bpp.max(8))-qbpp,((q+33)/64).max(2)];
    for (out,value) in std::slice::from_raw_parts_mut(dst,44).chunks_exact_mut(4).zip(values){
        out.copy_from_slice(&(value as u32).to_le_bytes());
    }
    *count=44;true
}
