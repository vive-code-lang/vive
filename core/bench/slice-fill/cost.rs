#![deny(unsafe_op_in_unsafe_fn)]

fn fold(h:u64,v:u64)->u64 {h.wrapping_mul(33).wrapping_add(v)}

#[cfg(words)]
#[inline(never)]
#[unsafe(no_mangle)]
pub fn xatu_fill_words(v:&mut [u64],first:usize,stop:usize,value:u64)->bool {
    if let Some(span)=v.get_mut(first..stop) {
        span.fill(value);true
    } else { false }
}
#[cfg(words)]
#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn vive_fill(n:u64,lo:u64,hi:u64,value:u64,h:&mut u64)->bool {
    let mut v:Vec<_>=(0..n).map(|i|i&3).collect();
    let edge=if xatu_fill_words(&mut v,lo as usize,hi as usize,value){11}else{13};
    *h=v.iter().rev().fold(edge,|d,x|fold(d,*x));true
}
#[cfg(not(words))]
mod owned {
    use super::fold;
    pub struct Item { words:Box<[u64]> }
    const _:()=assert!(std::mem::size_of::<Item>()==16);
    impl Item {
        fn new(v:u64)->Self {Self{words:Box::new([v,v^90])}}
    }
    impl Clone for Item {
        fn clone(&self)->Self {Self::new(self.words[0])}
        fn clone_from(&mut self,source:&Self) {
            if cfg!(replacing) {*self=source.clone()} else {self.words.copy_from_slice(&source.words)}
        }
    }
    #[inline(never)]
    #[unsafe(no_mangle)]
    pub fn xatu_fill_with(v:&mut [Item],lo:usize,hi:usize,count:&mut u64)->u64 {
        let Some(span)=v.get_mut(lo..hi) else{return 13};
        span.fill_with(|| {let t=*count;*count+=1;Item::new(t+32)});
        11
    }
    #[inline(never)]
    #[unsafe(no_mangle)]
    pub fn xatu_fill_clone(v:&mut [Item],lo:usize,hi:usize,count:&mut u64)->u64 {
        let seed=Item::new(19);
        let Some(span)=v.get_mut(lo..hi) else{return 13};
        span.fill(seed);
        *count=span.len().saturating_sub(1) as u64;
        11
    }
    #[inline(never)]
    #[unsafe(no_mangle)]
    pub extern "C" fn vive_fill(n:u64,lo:u64,hi:u64,mode:u64,_halt:u64,h:&mut u64)->bool {
        let mut v:Vec<_>=(0..n).map(|i|Item::new(i&3)).collect();
        let mut count=0;
        let edge=if mode==0 { xatu_fill_with(&mut v,lo as usize,hi as usize,&mut count) }
                 else { xatu_fill_clone(&mut v,lo as usize,hi as usize,&mut count) };
        let mut result=fold(edge,count);
        while let Some(x)=v.pop(){result=fold(result,x.words[0]);}
        *h=result;true
    }
}
