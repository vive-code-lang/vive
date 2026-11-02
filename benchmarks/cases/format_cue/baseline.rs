mod views;
use views::{admit,out,write};
struct Writer<'a> { bytes:&'a mut [u8], pos:usize }
impl Writer<'_> {
    fn byte(&mut self,b:u8)->bool {
        let Some(slot)=self.bytes.get_mut(self.pos) else { return false };
        *slot=b; self.pos+=1; true
    }
    fn field(&mut self,id:u8,value:u64)->bool {
        let data=value.to_be_bytes();
        let first=data.iter().position(|&b| b!=0).unwrap_or(7);
        let width=8-first;
        if !self.byte(id) || !self.byte(0x80|width as u8) || width>self.bytes.len()-self.pos { return false; }
        self.bytes[self.pos..self.pos+width].copy_from_slice(&data[first..]); self.pos+=width; true
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_format_cue(dst:*mut u8,n:usize,track:u64,ticks:u64,segment_size:u64,
        cluster_start:u64,cluster_size:u64,block_start:u64,written:*mut u64)->bool {
    if !admit([write(dst,n),out(written)]) || track==0 || ticks>i64::MAX as u64 || n==0 { return false; }
    let Some(cluster)=cluster_start.checked_sub(segment_size).and_then(|v|v.checked_sub(8)) else { return false };
    let Some(relative)=block_start.checked_sub(cluster_size).and_then(|v|v.checked_sub(8)) else { return false };
    if cluster_size<cluster_start { return false; }
    let mut writer=Writer{bytes:std::slice::from_raw_parts_mut(dst,n),pos:0};
    if !writer.byte(0xbb) || !writer.byte(0x80) || !writer.field(0xb3,ticks) || !writer.byte(0xb7) { return false; }
    let positions=writer.pos;
    if !writer.byte(0x80) || !writer.field(0xf7,track) || !writer.field(0xf1,cluster) || !writer.field(0xf0,relative) { return false; }
    writer.bytes[positions]=0x80|(writer.pos-positions-1) as u8;
    writer.bytes[1]=0x80|(writer.pos-2) as u8; written.write(writer.pos as u64); true
}
