mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_index(p:*const u8,len:usize,d:*mut u8,cap:usize,count:u64,stride:u64,be:u64,bytes_n:u64,frames:u64,priming:u64,tail:u64,entries:*mut u64,total:*mut u64,duration:*mut u64)->bool {
    if !admit([read(p,len),write(d,cap),out(entries),out(total),out(duration)]) {return false}
    let mut input=bytes(p,len).iter();
    let mut length=|fixed| { if fixed!=0{return Some(fixed)} let mut n=0;
        for _ in 0..4 {let b=*input.next()?; n=(n<<7)+(b&127) as u64;if b<128 {break}} Some(n)};
    let put=|at:u64,v:u64| {if at>cap as u64 || cap as u64-at<8 {return false}
        let wire=if be!=0 {v.to_be_bytes()} else {v.to_le_bytes()};
        std::ptr::copy_nonoverlapping(wire.as_ptr(),d.add(at as usize),8); true};
    let (mut used,mut pos,mut ts,mut prior)=(0u64,0u64,0u64.wrapping_sub(priming),0u64);
    for _ in 0..count {if used!=0 && prior==ts {used-=1} let at=used.wrapping_mul(stride);used+=1;
        if !put(at,pos) || !put(at.wrapping_add(8),ts) {return false} prior=ts;
        let (Some(n),Some(step))=(length(bytes_n),length(frames)) else{return false};
        pos=pos.wrapping_add(n); ts=ts.wrapping_add(step);
    }
    ts=ts.wrapping_sub(tail);if ts>i64::MAX as u64{return false} *entries=used;*total=pos;*duration=ts;true
}
