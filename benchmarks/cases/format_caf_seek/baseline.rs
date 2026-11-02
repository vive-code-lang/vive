mod views;
use views::*;
#[no_mangle]
pub unsafe extern "C" fn rust_format_caf_seek(p:*const u8,n:usize,stride:u64,be:u64,count:u64,target:u64,back:u64,packet:*mut u64)->bool {
    if !admit([read(p,n),out(packet)]) {return false}
    if back != 0 && target == i64::MAX as u64 {
        if count == 0 { return false }
        *packet = count - 1;
        return true
    }
    let data=bytes(p,n);let (mut lo,mut hi)=(0,count);
    while lo<hi {let mid=lo+(hi-lo)/2;let at=mid.wrapping_mul(stride).wrapping_add(8) as usize;
        let Some(word)=data.get(at..).and_then(|s|s.get(..8)) else{return false};
        let word=word.try_into().unwrap();let timestamp=if be!=0{i64::from_be_bytes(word)}else{i64::from_le_bytes(word)};
        if timestamp<(target as i64) || (back!=0 && timestamp==target as i64) {lo=mid+1} else {hi=mid}
    }
    if back!=0 {if lo==0{return false} lo-=1} else if lo==count{return false}
    *packet=lo; true
}
