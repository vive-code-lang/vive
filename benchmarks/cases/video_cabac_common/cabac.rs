// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub fn load32(p:&[u8])->u32{u32::from_le_bytes(p[..4].try_into().unwrap())}
pub struct Reader<'a>{pub src:&'a [u8],pub table:&'a [u8],pub states:&'a mut [u8],pub low:u32,pub range:u32,pub pos:usize}
impl Reader<'_>{
    fn refill(&mut self,shift:u32)->Option<()>{
        let p=self.src.get(self.pos..)?.get(..2)?;
        let pair=u32::from(u16::from_be_bytes([p[0],p[1]]));
        self.low=self.low.wrapping_add((2*pair).wrapping_sub(65535)<<shift);
        self.pos+=2;Some(())
    }
    pub fn regular(&mut self,index:usize)->Option<u8>{
        let state=usize::from(self.states[index]);
        if state>=128{return None;}
        let lps=u32::from(self.table[512+2*(self.range as usize&192)+state]);
        self.range=self.range.wrapping_sub(lps);
        let mut bit=(state&1)as u8;
        let shift=if self.low>self.range<<17{
            self.low-=self.range<<17;self.range=lps;bit^=1;
            self.states[index]=self.table[1024+127-state];
            self.table[lps as usize] as u32
        }else{
            self.states[index]=self.table[1024+128+state];u32::from(self.range<256)
        };
        self.low=self.low.wrapping_shl(shift);self.range=self.range.wrapping_shl(shift);
        if self.low&65535==0{
            let zeros=self.low.trailing_zeros();if zeros>23{return None;}
            self.refill(zeros-16)?;
        }
        Some(bit)
    }
    fn bypass(&mut self)->Option<u8>{
        self.low<<=1;if self.low&65535==0{self.refill(0)?;}
        let cut=self.range<<17;let bit=self.low>=cut;
        if bit{self.low-=cut;}
        Some(bit as u8)
    }
    pub fn terminate(&mut self)->Option<bool>{
        self.range-=2;
        if self.low>=self.range<<17{return Some(true);}
        if self.range<256{self.low<<=1;self.range<<=1;}
        if self.low&65535==0{self.refill(0)?;}
        Some(false)
    }
    fn level(&mut self,node:&mut usize)->Option<i32>{
        let mut v;
        if self.regular(247+if *node<4{*node+1}else{0})?==0{
            v=1;if *node<3{*node+=1;}
        }else{
            let context=247+if *node<4{5}else{(*node+2).min(9)};
            *node=if *node<4{4}else{(*node+1).min(7)};
            v=2;
            while v<15 && self.regular(context)?!=0{v+=1;}
            if v==15{
                let mut k=0;
                while self.bypass()?!=0 && k<23{k+=1;}
                v=1;for _ in 0..k{v=2*v+i32::from(self.bypass()?);}
                v+=14;
            }
        }
        if self.bypass()?!=0{v=-v;}
        Some(v)
    }
    pub fn block(&mut self,scan:&[u8],factors:&[u8],coeff:&mut[u8],order:&mut[u8],
                 field:bool,wide:bool,cbf:usize)->Option<usize>{
        if self.regular(cbf)?==0{return Some(0);}
        let (sig,last)=if field{(306,367)}else{(134,195)};
        let mut count=0;
        for i in 0..16{
            if i<15&&self.regular(sig+i)?==0{continue;}
            order[count]=i as u8;count+=1;
            if i<15&&self.regular(last+i)?!=0{break;}
        }
        let mut node=0;
        for &ix in order[..count].iter().rev(){
            let v=self.level(&mut node)?;
            let j=usize::from(scan[usize::from(ix)]);
            if j>=16{return None;}
            let scale=load32(&factors[4*j..]);
            let adjusted=((v as u32).wrapping_mul(scale).wrapping_add(32)as i32>>6).to_le_bytes();
            let size=if wide{4}else{2};
            coeff[j*size..(j+1)*size].copy_from_slice(&adjusted[..size]);
        }
        Some(count)
    }
}
