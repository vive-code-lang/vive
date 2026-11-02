// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
const fn crc_table(poly:u16,width:usize)->[u16;256]{
    let mut out=[0;256];let mut i=0;
    while i<256{let mut x=(i as u16)<<(width-8);let mut j=0;
        while j<8{x=if x&(1<<(width-1))!=0{(x<<1)^poly}else{x<<1};j+=1;}
        out[i]=if width==8{x&255}else{x};i+=1;}out
}
const CRC8:[u16;256]=crc_table(7,8);
const CRC16:[u16;256]=crc_table(0x8005,16);
struct Bits<'a>{data:&'a [u8],at:usize}
impl Bits<'_>{
    fn signed(&mut self,width:usize)->i32{
        let shift=self.at%8;
        let n=(shift+width+7)/8;
        let value=self.data[self.at/8..self.at/8+n].iter().fold(0u32,|v,&b|(v<<8)|u32::from(b));
        self.at+=width;
        (((value>>(8*n-shift-width))<<(32-width)) as i32)>>(32-width)
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_flac_stereo(src:*const u8,n:usize,dst:*mut u8,cap:usize,pcm:&mut u64,consumed:&mut u64)->bool{
    let data=unsafe{slice::from_raw_parts(src,n)};
    if n<7||data[..3]!=[255,248,137]||data[4]!=0||data[6]!=2{return false;}
    let (bits,side,width)=match data[3]{0x18=>(16,0,2),0xa8=>(16,1,2),0x1c=>(24,0,4),_=>return false};
    let other=7+32*bits;let end=other+1+32*(bits+side)+2;
    if n<end||cap<512*width||data[other]!=2{return false;}
    let h=data[..6].iter().fold(0u16,|v,&b|CRC8[(v^u16::from(b)) as usize]);
    let c=data[..end].iter().fold(0u16,|v,&b|(v<<8)^CRC16[((v>>8)^u16::from(b)) as usize]);
    if h!=0||c!=0{return false;}
    let mut a=Bits{data:&data[7..other],at:0};let mut b=Bits{data:&data[other+1..end-2],at:0};
    let output=unsafe{slice::from_raw_parts_mut(dst,512*width)};
    for pair in output.chunks_exact_mut(2*width){
        let l=a.signed(bits);let r=b.signed(bits+side);
        let (l,r)=if side==0{(l,r)}else{let mid=2*l+(r&1);((mid+r)>>1,(mid-r)>>1)};
        for (value,bytes) in [l,r].iter().zip(pair.chunks_exact_mut(width)){
            bytes.copy_from_slice(&(value<<(width*8-bits)).to_le_bytes()[..width]);
        }
    }
    *pcm=output.len() as u64;*consumed=end as u64;true
}
