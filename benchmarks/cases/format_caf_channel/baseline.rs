mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_channel(p:*const u8,n:usize,size:u64,existing:u64,strict:u64,mode:*mut u64,tag:*mut u64,mask:*mut u64,declared:*mut u64,descriptions:*mut u64,channels:*mut u64,skip:*mut u64)->bool{
    if !admit([read(p,n),out(mode),out(tag),out(mask),out(declared),out(descriptions),out(channels),out(skip)]) || n<12 || size<12 || size>i64::MAX as u64{return false}
    let b=bytes(p,n);let be=|i:usize|u32::from_be_bytes(b[i..i+4].try_into().unwrap()) as u64;
    let(layout,bitmap,rows)=(be(0),be(4),be(8));let(mut room,mut ch,mut desc)=(size-12,existing,0);
    let kind=if rows*20>room {room=0;0} else if layout==0 {if rows==0 || ch>rows || (strict!=0 && ch!=rows){return false}desc=ch;room-=ch*20;1}
        else if layout==0x10000 {if bitmap<0x40000 && (ch==0 || ch==bitmap.count_ones() as u64){2}else{4}}
        else if layout&65535!=0 && (ch==0 || ch==layout&65535){ch=layout&65535;3}else{4};
    *mode=kind;*tag=layout;*mask=bitmap;*declared=rows;*descriptions=desc;*channels=ch;*skip=room;true
}
