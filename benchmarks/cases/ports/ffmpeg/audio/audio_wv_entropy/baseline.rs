// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
extern "C" { static audio_wv_exp: [u8;256]; static audio_wv_log: [u8;256]; }

struct Bits<'a> { bytes: &'a [u8], at: usize }
impl Bits<'_> {
    fn window(&self) -> u64 {
        let bytes = &self.bytes[self.at/8..];
        let value = match bytes.get(..8) {
            Some(first) => u64::from_le_bytes(first.try_into().unwrap()),
            None => bytes.iter().rev().fold(0, |word, &b| (word << 8) | u64::from(b)),
        };
        value >> (self.at % 8)
    }
    fn take(&mut self, width: u32) -> Option<u32> {
        if self.at + width as usize > self.bytes.len()*8 { return None; }
        let value = self.window() & ((1u64 << width)-1);
        self.at += width as usize;
        Some(value as u32)
    }
    fn ones(&mut self) -> Option<u32> {
        let room = self.bytes.len()*8-self.at;
        let count = self.window().trailing_ones().min(33) as usize;
        self.at += if count < 33 { (count+1).min(room) } else { 33 };
        if count == 33 || count < room { Some(count as u32) } else { None }
    }
    fn extended(&mut self, n: u32) -> Option<u32> {
        match n {
            0 | 1 => Some(n),
            2..=31 => Some((1 << (n-1)) | self.take(n-1)?),
            _ => None,
        }
    }
    fn truncated_binary(&mut self, max: u32) -> Option<u32> {
        if max == 0 { return Some(0); }
        let n = max.ilog2();
        let cutoff = ((1u64 << (n+1))-u64::from(max)-1) as u32;
        let x = self.take(n)?;
        Some(if x < cutoff { x } else { 2*x-cutoff+self.take(1)? })
    }
}

fn decay(x:u32)->u32 { ((x.wrapping_add(128) as i32)>>8) as u32 }
fn log2(x:u32)->u32 {
    if x<=1 { return x*256; }
    let x=x.wrapping_add(x>>9);
    let bits=(32-x.leading_zeros()).max(1);
    let byte=if bits<9 { x<<(9-bits) } else { x>>(bits-9) };
    bits*256+u32::from(unsafe { audio_wv_log[(byte&255) as usize] })
}
fn exp2(x:i32)->u32 {
    let signed=i32::from(x as i16);
    let x=signed.unsigned_abs();
    let shift=x>>8;
    if shift>31 { return 0x80000000; }
    let n=256+u32::from(unsafe { audio_wv_exp[(x&255) as usize] });
    let value=if shift<=9 { n>>(9-shift) } else { n<<(shift-9) };
    if signed<0 { value.wrapping_neg() } else { value }
}
fn update_median(value:&mut u32,order:usize,increase:bool)->u32 {
    let divisor=128>>order;
    let base=((*value as i32>>4)+1) as u32;
    let numerator=value.wrapping_add(divisor).wrapping_sub(if increase{0}else{2});
    let step=(numerator as i32)/(divisor as i32);
    *value=value.wrapping_add((step*if increase{5}else{-2}) as u32);
    base
}
fn sample(r:&mut Bits<'_>, state:&mut [u32;17], channel:usize, hybrid:bool)->Option<u32> {
    let at=7*channel;
    if state[0]<2 && state[7]<2 && state[14]==0 && state[15]==0 {
        if state[16]==0 {
            let n=r.ones()?;
            state[16]=r.extended(n)?;
            if state[16]!=0 { state[..3].fill(0);state[7..10].fill(0); }
        } else { state[16]-=1; }
        if state[16]!=0 { state[at+3]=state[at+3].wrapping_sub(decay(state[at+3])); return Some(0); }
    }
    let symbol=if state[14]!=0 {
        state[14]=0;0
    } else {
        let mut prefix=r.ones()?;
        if prefix==16 { let n=r.ones()?;prefix+=r.extended(n)?; }
        let n=prefix/2+state[15];
        state[15]=prefix%2;state[14]=1-state[15];n
    };
    let ch=&mut state[at..at+7];
    if hybrid {
        ch[5]=ch[5].checked_add(ch[6])?;
        let level=decay(ch[3]) as i32-(ch[5]>>16) as i32+256;
        ch[4]=if level>0 {exp2(level)} else {0};
    }
    let mut base=0u32;
    let mut span=0;
    for (order,m) in ch[..3].iter_mut().enumerate().take(1+symbol as usize) {
        let width=update_median(m,order,symbol>order as u32);
        span=width.wrapping_sub(1);
        let times=if order==2 {symbol-2} else {u32::from(symbol>order as u32)};
        base=base.wrapping_add(width.wrapping_mul(times));
    }
    let value=if ch[4]==0 {
        let x=base.wrapping_add(r.truncated_binary(span)?);
        if r.at>=r.bytes.len()*8 {return None;} x
    } else {
        loop {
            let midpoint=base.wrapping_mul(2).wrapping_add(span).wrapping_add(1)>>1;
            if span as i32<=ch[4] as i32 {break midpoint;}
            if r.take(1)?==0 {span=midpoint.wrapping_sub(base).wrapping_sub(1);}
            else {span=span.wrapping_sub(midpoint.wrapping_sub(base));base=midpoint;}
        }
    };
    let negative=r.take(1)?!=0;
    if hybrid {ch[3]=ch[3].wrapping_add(log2(value)).wrapping_sub(decay(ch[3]));}
    Some(if negative {!value} else {value})
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_wv_entropy(src:*const u8,size:usize,entropy:*mut u8,state_size:usize,
    dst:*mut u8,capacity:usize,count:u64,stereo:u64,hybrid:u64,completed:&mut u64,cursor:&mut u64,status:&mut u64)->bool{
    if stereo>1||hybrid>1||stereo+hybrid>1||state_size<68||count>0x3fffffff||(capacity as u64)<count*4{return false;}
    let wire=unsafe{slice::from_raw_parts_mut(entropy,68)};
    let mut state:[u32;17]=std::array::from_fn(|i|u32::from_le_bytes(wire[i*4..i*4+4].try_into().unwrap()));
    let mut r=Bits{bytes:unsafe{slice::from_raw_parts(src,size)},at:0};
    let output=unsafe{slice::from_raw_parts_mut(dst,4*count as usize)};
    *completed=0;*status=0;
    for (i,lane) in output.chunks_exact_mut(4).enumerate(){
        match sample(&mut r,&mut state,i&(stereo as usize),hybrid!=0){
            Some(x)=>{lane.copy_from_slice(&x.to_le_bytes());*completed+=1;}
            None=>{*status=if r.at<size*8{1}else{3};break;}
        }
    }
    for (word,bytes) in state.iter().zip(wire.chunks_exact_mut(4)){bytes.copy_from_slice(&word.to_le_bytes());}
    *cursor=r.at as u64;true
}
