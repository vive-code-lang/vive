mod views;
use views::{admit,bytes,out,read};
#[no_mangle]
pub unsafe extern "C" fn rust_format_gif(src:*const u8,n:usize,used:*mut u64,pending:*mut u64,ended:*mut u64)->bool {
    if !admit([read(src,n),out(used),out(pending),out(ended)]) { return false; }
    let input=bytes(src,n);
    let (mut pos,mut split,mut terminated)=(0,0,0);
    while let Some(&size)=input.get(pos) {
        pos+=1;
        if size==0 { terminated=1; break; }
        if size as usize>n-pos { split=size; break; }
        pos+=size as usize;
    }
    used.write(pos as u64); pending.write(split as u64); ended.write(terminated); true
}
