// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
struct Bits<'a>{data:&'a[u8],byte:usize,cache:u64,held:u32}
impl Bits<'_>{
    fn fill(&mut self){while self.byte<self.data.len()&&self.held<=56{self.cache=self.cache<<8|u64::from(self.data[self.byte]);self.byte+=1;self.held+=8;}}
    fn take(&mut self,n:u32)->Option<u64>{
        if self.held<n{self.fill();}
        self.held=self.held.checked_sub(n)?;
        Some((self.cache>>self.held)&((1u64<<n)-1))
    }
    fn unary(&mut self)->Option<u64>{
        let mut q=0;
        loop{
            if self.held==0{self.fill();}
            if self.held==0{return None;}
            let zeros=(self.cache<<(64-self.held)).leading_zeros();
            if zeros<self.held{self.held-=zeros+1;return Some(q+u64::from(zeros));}
            q+=u64::from(self.held);self.held=0;
        }
    }
}
fn decode(src:&[u8],count:usize)->Option<(Vec<i16>,u64)>{
    let first=match src.first()?{16=>false,18=>true,_=>return None};
    let mut bits=Bits{data:src,byte:1,cache:0,held:0};
    let mut values=Vec::with_capacity(count);
    if first{values.push(bits.take(16)? as i16);}
    if bits.take(6)?!=0{return None;}
    let k=bits.take(4)? as u32;
    if k>=15{return None;}
    while values.len()<count{
        let q=bits.unary()?;
        if q>(0xfffffffeu64>>k){return None;}
        let z=(q<<k)|bits.take(k)?;
        if z>0xfffffffe{return None;}
        let residual=(z>>1) as i64 ^ -((z&1) as i64);
        let value=residual+if first{i64::from(*values.last()?)}else{0};
        values.push(i16::try_from(value).ok()?);
    }
    Some((values,(bits.byte*8) as u64-u64::from(bits.held)))
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_flac_rice(src:*const u8,n:usize,dst:*mut u8,cap:usize,count:u64,next:&mut u64)->bool{
    if count==0||count>65535||2*count>cap as u64{return false;}
    let Some((values,end))=decode(unsafe{slice::from_raw_parts(src,n)},count as usize)else{return false};
    for (out,x) in unsafe{slice::from_raw_parts_mut(dst,2*count as usize)}.chunks_exact_mut(2).zip(values){
        out.copy_from_slice(&x.to_le_bytes());
    }
    *next=end;true
}
