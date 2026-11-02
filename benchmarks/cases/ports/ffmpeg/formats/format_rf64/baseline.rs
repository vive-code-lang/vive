mod views;
use views::{admit,bytes,out,read};
#[no_mangle]
pub unsafe extern "C" fn rust_format_rf64(src:*const u8,n:usize,size:u64,strict:u64,
        left:*mut u64,data:*mut u64,samples:*mut u64,rows:*mut u64)->bool {
    if !admit([read(src,n),out(left),out(data),out(samples),out(rows)]) || n<24 || size<24 { return false; }
    let b=bytes(src,n);
    let field=|i:usize| u64::from_le_bytes(b[i..i+8].try_into().unwrap());
    let (riff,mut payload,count)=(field(0),field(8),field(16));
    let (mut rest,mut entries)=(u64::MAX,0);
    if strict==0 {
        if payload>i64::MAX as u64 || count>i64::MAX as u64 { return false; }
    } else {
        if n<28 || size<28 { return false; }
        entries=u32::from_le_bytes(b[24..28].try_into().unwrap()) as u64;
        if 28+12*entries>size { return false; }
        if riff==0 || riff==u64::MAX { if payload==0 { payload=u64::MAX; } }
        else {
            let overhead=size.wrapping_add(size&1).wrapping_add(12);
            if riff>i64::MAX as u64 || overhead>riff || payload>riff-overhead { return false; }
            rest=riff-overhead;
        }
    }
    left.write(rest); data.write(payload); samples.write(count); rows.write(entries); true
}
