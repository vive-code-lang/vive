// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
unsafe fn trace_control(src:*const u8,n:usize,p:*const u8,count:usize,dst:*mut u8,nd:usize,next:*mut u64)->bool{
    use ranges::{admitted,read,write,result};
    if !admitted([read(src,n),read(p,count),write(dst,nd),result(next)])||n==0||count>nd{return false;}
    let bytes=std::slice::from_raw_parts(src,n);let mut range=255u32;let mut value=u32::from(bytes[0]);let mut pos=8usize;
    let probs=if count==0{&[]}else{std::slice::from_raw_parts(p,count)};
    let output=if nd==0{&mut[]}else{std::slice::from_raw_parts_mut(dst,nd)};
    for (&prob,bit) in probs.iter().zip(output){
        if range<128{
            let width=(range.leading_zeros()-24)as usize;
            if pos+width>8*n+7{return false;}
            let j=pos/8;let pair=u16::from_be_bytes([*bytes.get(j).unwrap_or(&0),*bytes.get(j+1).unwrap_or(&0)])as u32;
            value=(value<<width)+((pair>>(16-pos%8-width))&((1<<width)-1));range<<=width;pos+=width;
        }
        let split=1+((range-1)*u32::from(prob)>>8);
        if value<split{*bit=0;range=split;}else{*bit=1;value-=split;range-=split;}
        range=(range+(value>>8))&255;value&=255;
    }
    *next=((pos as u64)<<16)+u64::from(range<<8)+u64::from(value);true
}
