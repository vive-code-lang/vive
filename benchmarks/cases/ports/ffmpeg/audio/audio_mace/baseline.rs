// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
extern "C" { static mace_outer: [i16;512]; static mace_middle: [i16;256]; }
fn clip(n:i32)->i32 { if n < -32768 { -32767 } else { n.min(32767) } }

struct State { index:i16, factor:i16, older:i16, previous:i16, level:i16 }
impl State {
    fn code(&mut self, bits:usize, middle:bool)->i32 {
        let (table,step,half):(&[i16],&[i32],usize)=if middle {
            (unsafe{&mace_middle},&[-18,140,140,-18],2)
        } else {
            (unsafe{&mace_outer},&[-13,8,76,222,222,76,8,-13],4)
        };
        let col=if bits>=half { 2*half-1-bits } else { bits };
        let index=((self.index as usize)&0x7f0)>>4;
        let raw=i32::from(table[index*half+col]);
        self.index=((i32::from(self.index)+step[bits]-i32::from(self.index>>5)) as i16).max(0);
        if bits>=half { !raw } else { raw }
    }
    fn decode(&mut self, byte:u8, triple:bool, output:&mut [u8]) {
        let (first,last)=if triple {(byte&7,byte>>5)} else {(byte>>5,byte&7)};
        let codes=[first,(byte>>3)&3,last];
        let mut pos=0;
        for (i,&code) in codes.iter().enumerate() {
            let delta=self.code(usize::from(code),i==1);
            let mut sample=clip(delta+i32::from(self.level));
            let mut emit=|x:i32|{ output[pos..pos+2].fill((x>>8) as u8);pos+=2; };
            if triple {
                self.level=(sample-(sample>>3)) as i16;emit(sample);
            } else {
                let update=if (i32::from(self.previous)^delta)<0 {-314} else {506};
                self.factor=clip(i32::from(self.factor)+update) as i16;
                self.level=((sample*i32::from(self.factor))>>15) as i16;
                sample>>=1;
                let older=i32::from(self.older);
                let previous=i32::from(self.previous);
                let quarter=(older-sample)>>2;
                emit(previous+older-quarter);emit(previous+sample+quarter);
                self.older=self.previous;self.previous=sample as i16;
            }
        }
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mace(src:*const u8,size:usize,dst:*mut u8,cap:usize,state:*mut u8,
    state_size:usize,channels:u64,channel:u64,triple:u64,samples:&mut u64)->bool {
    if !(1..=2).contains(&channels)||channel>=channels||triple>1{return false;}
    let width=1usize<<triple;let group=width*channels as usize;let groups=size/group;
    if size!=0&&groups==0||state_size<10||cap<12*groups{return false;}
    let words=unsafe{slice::from_raw_parts_mut(state,10)};
    let read=|i:usize|i16::from_le_bytes([words[2*i],words[2*i+1]]);
    let mut s=State{index:read(0),factor:read(1),older:read(2),previous:read(3),level:read(4)};
    let data=unsafe{slice::from_raw_parts(src,size)};
    let out=unsafe{slice::from_raw_parts_mut(dst,12*groups)};
    let start=width*channel as usize;
    for (packet,plane) in data.chunks_exact(group).zip(out.chunks_exact_mut(12)) {
        for (&b,output) in packet[start..start+width].iter().zip(plane.chunks_exact_mut(12/width)) {
            s.decode(b,triple!=0,output);
        }
    }
    for (x,dst) in [s.index,s.factor,s.older,s.previous,s.level].iter().zip(words.chunks_exact_mut(2)) {
        dst.copy_from_slice(&x.to_le_bytes());
    }
    *samples=(groups*6) as u64;true
}
