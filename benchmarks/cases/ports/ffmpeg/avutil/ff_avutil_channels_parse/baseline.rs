// SPDX-License-Identifier: LGPL-2.1-or-later
use std::slice;
fn integer(data:&[u8],limit:u64)->(usize,u32,bool) {
    let mut pos=0;
    while data.get(pos).is_some_and(|c|c.is_ascii_whitespace()){pos+=1;}
    let negative=data.get(pos)==Some(&b'-');
    if negative || data.get(pos)==Some(&b'+'){pos+=1;}
    let mut base=10;
    if data.get(pos)==Some(&b'0') {
        base=8;
        if data.get(pos+1).is_some_and(|b|b.eq_ignore_ascii_case(&b'x')) && data.get(pos+2).is_some_and(|c|c.is_ascii_hexdigit()) {base=16;pos+=2;}
    }
    let start=pos;let mut value=0u64;let mut overflow=false;let maximum=limit+u64::from(negative);
    while let Some(&byte)=data.get(pos) {
        let Some(digit)=(byte as char).to_digit(base) else{break};
        if value>(maximum-u64::from(digit))/u64::from(base) {overflow=true;value=maximum;}
        else {value=value*u64::from(base)+u64::from(digit);}
        pos+=1;
    }
    if pos==start {return(0,0,false);}
    (pos,(if negative {value.wrapping_neg()}else{value}) as u32,overflow)
}
#[no_mangle]
pub unsafe extern "C" fn parse(input:*const u8,len:usize,table:*const u8,bytes:usize,stride:usize,limit:u64,id:&mut u64,range:&mut u64)->bool {
    if stride<4{return false;}
    let text=slice::from_raw_parts(input,len);let rows=slice::from_raw_parts(table,bytes);
    let mut found=u32::MAX;let mut overflow=false;
    if text.starts_with(b"AMBI") || text.starts_with(b"USR") {
        let ambi=text.starts_with(b"AMBI");let prefix=if ambi{4}else{3};
        let (end,value,over)=integer(&text[prefix..],limit);overflow=over;
        if ambi && value<1024 {found=value+1024;}
        if !ambi && prefix+end==len && value<0x8000_0000 {found=value;}
    } else if text==b"UNK" {found=768;} else if text==b"UNSD"{found=512;}
    else if !text.is_empty() && len<=4 {
        let mut key=[0;4];key[..len].copy_from_slice(text);
        for (i,row) in rows.chunks(stride).enumerate(){
            if row.len()<4{return false;}
            if row[..4]==key{found=i as u32;break;}
        }
    }
    *id=u64::from(found);*range=u64::from(overflow);true
}
