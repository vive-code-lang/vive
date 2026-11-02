// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges{include!("ranges.rs");}
use ranges::{admitted,read,write,result};
const MODEL:&[u8]=include_bytes!("model-tables.bin");
struct Range<'a>{p:&'a[u8],pos:usize,range:u32,value:u32}
impl Range<'_>{
    fn bit(&mut self,prob:u8)->Option<u8>{
        if self.range<128{
            let shift=(self.range.leading_zeros()-24)as usize;
            if self.pos+shift>8*self.p.len()+7{return None;}
            let at=self.pos/8;
            let pair=u16::from_be_bytes([*self.p.get(at).unwrap_or(&0),*self.p.get(at+1).unwrap_or(&0)])as u32;
            self.value=(self.value<<shift)+((pair>>(16-self.pos%8-shift))&((1<<shift)-1));self.range<<=shift;self.pos+=shift;
        }
        let cut=1+((self.range-1)*u32::from(prob)>>8);let bit=self.value>=cut;
        if bit{self.value-=cut;self.range-=cut;}else{self.range=cut;}
        self.range=(self.range+(self.value>>8))&255;self.value&=255;Some(bit as u8)
    }
    fn literal(&mut self)->Option<u8>{let mut v=0;for _ in 0..8{v=2*v+self.bit(128)?;}Some(v)}
    fn header(&mut self,cfg:&mut[u8],key:bool)->Option<u64>{
        for (i,target) in cfg[128..1184].iter_mut().enumerate(){
            if self.bit(MODEL[i])?!=0{*target=self.literal()?;}else if key{*target=MODEL[1056+i];}
        }
        cfg[7]=self.bit(128)?;if cfg[7]!=0{cfg[8]=self.literal()?;}
        Some(((self.pos as u64)<<16)+u64::from(self.range<<8)+u64::from(self.value))
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_video_vp8_model(p:*const u8,n:usize,cfg:*mut u8,cap:usize,state:u64,key:u64,next:*mut u64)->bool{
    let range=((state>>8)&255)as u32;
    if !admitted([read(p,n),write(cfg,cap),result(next)])||cap<1184||key>1||range==0{return false;}
    let mut r=Range{p:if n==0{&[]}else{std::slice::from_raw_parts(p,n)},pos:(state>>16)as usize,range,value:(state&255)as u32};
    if let Some(end)=r.header(std::slice::from_raw_parts_mut(cfg,cap),key!=0){*next=end;true}else{false}
}
