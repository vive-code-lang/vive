// SPDX-License-Identifier: LGPL-2.1-or-later
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn render(names:*const u8,bytes:usize,special:*const u8,specials:usize,stride:usize,
    detail:usize,raw:u64,dst:*mut u8,cap:usize,length:&mut usize)->bool {
    if stride<4 || detail>=stride{return false;}
    let names=slice::from_raw_parts(names,bytes);let extra=slice::from_raw_parts(special,specials);
    let output=slice::from_raw_parts_mut(dst,cap);let id=raw as u32;
    let (rows,index,number)=if names.get(id as usize*stride).is_some_and(|&c|c!=0) {(names,id as usize,None)}
        else {match id {u32::MAX=>(extra,0,None),768=>(extra,1,None),512=>(extra,2,None),
                         1024..=2047=>(extra,4,Some((id-1024) as i32)),_=>(extra,3,Some(id as i32))}};
    let Some(text)=rows.get(index*stride+detail..) else{return false};
    let Some(end)=text.iter().position(|&c|c==0) else{return false};
    let mut written=0;
    for &byte in &text[..end] {let Some(to)=output.get_mut(written) else{return false};*to=byte;written+=1;}
    if let Some(value)=number {
        let mut digits=[0u8;11];let mut pos=digits.len();let mut absolute=value.unsigned_abs();
        loop {pos-=1;digits[pos]=b'0'+(absolute%10) as u8;absolute/=10;if absolute==0{break;}}
        if value<0 {pos-=1;digits[pos]=b'-';}
        for &byte in &digits[pos..]{let Some(to)=output.get_mut(written) else{return false};*to=byte;written+=1;}
    }
    *length=written;true
}
