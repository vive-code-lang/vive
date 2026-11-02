mod views;
use views::{admit,bytes,out,read};
extern "C" { fn ff_vive_annexb_save(job:u64,kind:u64,first:u64,at:u64,size:u64)->bool; }
#[no_mangle]
pub unsafe extern "C" fn rust_format_avc(src:*const u8,n:usize,width:u64,job:u64,mut state:u64,
                                         sps:u64,pps:u64,changed:*mut u64,total:*mut u64)->bool {
    if !admit([read(src,n),out(changed),out(total)]) || n==0 || !(1..=4).contains(&width) { return false; }
    let packet=bytes(src,n);
    let (mut pos,mut used)=(0,0u64);
    let mut saved=[false;2];
    state&=7;
    while pos<n {
        let body=pos+width as usize;
        let Some(prefix)=packet.get(pos..body) else { return false };
        let size=prefix.iter().fold(0usize,|a,&b| (a<<8)|usize::from(b));
        if size>n-body { return false; }
        pos=body+size;
        if size==0 { continue; }
        let kind=packet[body]&31;
        let second=packet.get(body+1).copied().unwrap_or(0);
        if matches!(kind,7|8) {
            let i=(kind-7) as usize;
            if !ff_vive_annexb_save(job,kind as u64,(!saved[i]) as u64,body as u64,size as u64) { return false; }
            saved[i]=true;
        } else if !saved.iter().any(|&b|b) {
            match kind {
                6 if second==0 && state&6==0 => {
                    if sps!=0 { used=used.wrapping_add(sps); state|=2; }
                    if pps!=0 { used=used.wrapping_add(pps); state|=4; }
                }
                5 if state&1!=0 || second&128!=0 => {
                    state|=1;
                    if state&4==0 {
                        if state&2!=0 { used=used.wrapping_add(pps); }
                        else { used=used.wrapping_add(sps).wrapping_add(pps); state&=!1; }
                    }
                }
                1 => state=1,
                _ => {}
            }
            used=used.wrapping_add(if used==0 {4} else {3}).wrapping_add(size as u64);
        }
    }
    changed.write(saved.iter().any(|&b|b) as u64); total.write(used); true
}
