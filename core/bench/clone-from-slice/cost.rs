extern "C" { fn clone_clock_start(mode:u64)->bool; fn clone_clock_stop(mode:u64)->bool; }

struct Item<const REUSE: bool>(Box<[u64;2]>);
impl<const REUSE: bool> Clone for Item<REUSE> {
    fn clone(&self)->Self { Self(self.0.clone()) }
    fn clone_from(&mut self,source:&Self) {
        if REUSE { *self.0=*source.0; }
        else { *self=source.clone(); }
    }
}
fn measure<T:Clone>(n:usize,lo:usize,hi:usize,mode:u64,make:impl Fn(u64)->T,value:impl Fn(&T)->u64)->u64 {
    let mut dst:Vec<T>=(0..n).map(|i|make(2000+i as u64)).collect();
    let src:Vec<T>=(0..hi-lo).map(|i|make(1000+i as u64)).collect();
    unsafe{clone_clock_start(mode);}
    dst[lo..hi].clone_from_slice(&src);
    unsafe{clone_clock_stop(mode);}
    dst.iter().chain(&src).fold(17u64,|d,x|d.wrapping_mul(131).wrapping_add(value(x)))
}
#[no_mangle]
pub extern "C" fn stock_clone(n:usize,lo:usize,hi:usize,mode:u64)->u64 {
    match mode {
        0=>measure(n,lo,hi,mode,|x|x,|x|*x),
        1=>measure(n,lo,hi,mode,|x|Item::<true>(Box::new([x,x^90])),|x|x.0[0]),
        _=>measure(n,lo,hi,mode,|x|Item::<false>(Box::new([x,x^90])),|x|x.0[0]),
    }
}
