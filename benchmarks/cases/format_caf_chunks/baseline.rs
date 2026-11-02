mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_chunks(p:*const u8,n:usize,body:u64,found:u64,seekable:u64,tag:*mut u64,size:*mut u64,target:*mut u64,audio:*mut u64)->bool{
    if !admit([read(p,n),out(tag),out(size),out(target),out(audio)]) || n<12{return false}
    let b=bytes(p,n);let mut code=u32::from_be_bytes(b[0..4].try_into().unwrap()) as u64;let len=u64::from_be_bytes(b[4..12].try_into().unwrap());let max=i64::MAX as u64;
    let mut payload=0;if code==0x64617461 {if body>max-4{return false} if len>max {payload=u64::MAX} else {if len<4 || len-4>max-body-4{return false} payload=len-4}}
    else if len>max && !matches!(code,0x6368616e|0x6b756b69|0x70616b74|0x696e666f){if found==0{return false}code=u64::MAX}
    let next=if seekable!=0 && len!=0 && len<=max {if body>max-len{return false}body+len}else{u64::MAX};
    *tag=code;*size=len;*target=next;*audio=payload;true
}
