mod views;
use views::{admit,bytes,out,read};
#[no_mangle]
pub unsafe extern "C" fn rust_format_mjpega(src:*const u8,n:usize,action:*mut u64,
        quant:*mut u64,huff:*mut u64,frame:*mut u64,scan:*mut u64,data:*mut u64)->bool {
    if !admit([read(src,n),out(action),out(quant),out(huff),out(frame),out(scan),out(data)]) { return false; }
    let b=bytes(src,n);
    let (mut a,mut q,mut h,mut f,mut s,mut d)=(0,0,0,0,0,0);
    for (i,&prefix) in b.iter().take(n.saturating_sub(1)).enumerate() {
        if prefix!=255 { continue; }
        let offset=i as u64+46;
        match b[i+1] {
            0xdb => q=offset, 0xc4 => h=offset, 0xc0 => f=offset,
            0xe1 if b.get(i+8..i+12)==Some(b"mjpg") => { a=2; break; }
            0xda => {
                a=1; s=offset;
                d=s+((u64::from(*b.get(i+2).unwrap_or(&0))<<8) | u64::from(*b.get(i+3).unwrap_or(&0)));
                break;
            }
            _ => {}
        }
    }
    action.write(a); quant.write(q); huff.write(h); frame.write(f); scan.write(s); data.write(d); true
}
