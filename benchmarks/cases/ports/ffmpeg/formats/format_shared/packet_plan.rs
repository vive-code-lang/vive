use crate::views::{admit,bytes,out,read};
extern "C" {
    fn ff_vive_hevc_grow_packet(job:u64,at:u64,size:u64,extra:u64,status:*mut u64)->bool;
    fn ff_vive_vvc_grow_packet(job:u64,at:u64,size:u64,extra:u64,status:*mut u64)->bool;
}
struct Nal { body:usize, size:usize, kind:u8 }
fn next<const VVC:bool>(packet:&[u8],pos:usize,width:u64)->Option<Nal> {
    if !(1..=4).contains(&width) { return None; }
    let body=pos.checked_add(width as usize)?;
    let size=packet.get(pos..body)?.iter().fold(0usize,|a,&b| a*256+usize::from(b));
    if size<2 || size>packet.len()-body { return None; }
    let kind=if VVC { packet[body+1]>>3 } else { (packet[body]>>1)&63 };
    Some(Nal{body,size,kind})
}
pub unsafe fn plan<const VVC:bool>(src:*const u8,n:usize,width:u64,extra:u64,job:u64,status:*mut u64)->bool {
    if !admit([read(src,n),out(status)]) { return false; }
    let packet=bytes(src,n);
    let (mut pos,mut first,mut insertion)=(0,None,None);
    while pos<n {
        let Some(nal)=next::<VVC>(packet,pos,width) else { return false };
        let candidate=if VVC { nal.kind!=20 } else { (32..=34).contains(&nal.kind) };
        if candidate && first.is_none() { first=Some(pos); }
        let irap=if VVC { (7..=11).contains(&nal.kind) } else { (16..=23).contains(&nal.kind) };
        if irap { insertion=Some(first.unwrap_or(pos)); break; }
        pos=nal.body+nal.size;
    }
    pos=0;
    while pos<n {
        let Some(nal)=next::<VVC>(packet,pos,width) else { return false };
        let prefix=if insertion==Some(pos) { extra } else { 0 };
        if (nal.size as u64+4).wrapping_add(prefix)>i32::MAX as u64 { return false; }
        let grow=if VVC { ff_vive_vvc_grow_packet } else { ff_vive_hevc_grow_packet };
        let mut failure=0;
        if !grow(job,nal.body as u64,nal.size as u64,prefix,&mut failure) { status.write(failure); return true; }
        pos=nal.body+nal.size;
    }
    status.write(0); true
}
