// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
const TABLES:&[u8]=include_bytes!("tables.bin");
const MODE:usize=4*528+38;
pub struct Reader<'a>{pub src:&'a[u8],pub high:u32,pub count:u32,pub code:u32,pub pos:usize}
impl Reader<'_>{
    fn bit(&mut self,p:u8)->u32{
        let shift=self.high.leading_zeros()-24;
        self.high<<=shift;self.code<<=shift;self.count+=shift;
        if self.count>=16&&self.pos<self.src.len(){
            self.count-=16;let pair=u16::from_be_bytes([self.src[self.pos],self.src[self.pos+1]]);
            self.code|=u32::from(pair)<<self.count;self.pos+=2;
        }
        let low=1+((self.high-1)*u32::from(p)>>8);let threshold=low<<16;
        if self.code<threshold{self.high=low;0}else{self.high-=low;self.code-=threshold;1}
    }
    pub fn outputs(&self,value:u32,bits:u32)->(u64,u64){
        ((u64::from(self.code)<<32)+u64::from(self.count),
         ((self.pos as u64)<<(8+bits))+(u64::from(value)<<8)+u64::from(self.high))
    }
    fn magnitude(&mut self,p:&[u8])->u32{
        const TREE:[usize;16]=[4,6,18,5,19,20,7,8,21,22,9,10,23,24,25,26];
        const PROBS:[u8;26]=[159,165,145,173,148,140,176,155,140,135,180,157,141,134,130,254,254,243,230,196,177,153,140,133,130,129];
        const OFF:[usize;7]=[0,1,3,6,10,15,26];const BASE:[u32;6]=[5,7,11,19,35,67];
        let mut node=3;
        while node<16{node=TREE[2*(node-3)+self.bit(p[node])as usize];}
        if node<=20{return (node-16)as u32;}
        let cat=node-21;let mut extra=0;
        for &prob in &PROBS[OFF[cat]..OFF[cat+1]]{extra=2*extra+self.bit(prob);}
        BASE[cat]+extra
    }
    pub fn tokens(&mut self,probs:&[u8],dst:&mut[u8],first:usize,ctx:usize,dc:u32,ac:u32)->u32{
        const SCAN:[usize;16]=[0,1,4,8,5,2,3,6,9,12,13,10,7,11,14,15];
        let mut i=first;let mut p=&probs[33*i+11*ctx..];
        if self.bit(p[0])==0{return 0;}
        while i<16{
            if self.bit(p[1])==0{i+=1;if i==16{break;}p=&probs[33*i..];continue;}
            let level=if self.bit(p[2])==0{1}else{self.magnitude(p)};
            let value=(level*if i==0{dc}else{ac})as u16;
            let signed=if self.bit(128)==0{value}else{value.wrapping_neg()};
            dst[2*SCAN[i]..2*SCAN[i]+2].copy_from_slice(&signed.to_le_bytes());
            i+=1;if i==16{break;}
            p=&probs[33*i+11*(if level==1{1}else{2})..];
            if self.bit(p[0])==0{break;}
        }
        i as u32
    }
    pub fn modes(&mut self,dst:&mut[u8],top:&mut[u8],left:&mut[u8],key:bool)->bool{
        for (i,output) in dst.iter_mut().take(16).enumerate(){
            let (x,y)=(i%4,i/4);
            if key&&(top[x]>=10||left[y]>=10){return false;}
            let p=MODE+if key{9*(10*top[x]as usize+left[y]as usize)}else{900};
            let mut node=0usize;
            loop{
                let branch=self.bit(TABLES[p+node])as usize;
                let child=TABLES[MODE+909+2*node+branch]as i8;
                if child<=0{*output=(-child)as u8;break;}node=child as usize;
            }
            if key{top[x]=*output;left[y]=*output;}
        }
        true
    }
    pub fn motion(&mut self,p:&[u8])->u32{
        let mut value;
        if self.bit(p[0])==0{
            let a=self.bit(p[2]);let j=3+3*a as usize;let b=self.bit(p[j]);value=4*a+2*b+self.bit(p[j+1+b as usize]);
        }else{
            value=0;for i in 0..3{value|=self.bit(p[9+i])<<i;}
            for i in (4..=9).rev(){value|=self.bit(p[9+i])<<i;}
            value|=(if value<16{1}else{self.bit(p[12])})<<3;
        }
        if value!=0&&self.bit(p[1])!=0{value.wrapping_neg()&65535}else{value}
    }
}
pub fn cursor(size:usize,high:u64,count:u64,code:u64)->bool{
    size%2==0&&(1..=255).contains(&high)&&count<=15&&code<=u32::MAX as u64
}
