#[no_mangle]
pub unsafe extern "C" fn rust_opt_window(n:u64,side:u64,last:u64,out:*mut u64)->bool {
    if out.is_null() || last>=n {return false}
    let words:Vec<u64>=(0..n).map(|i|i+9).collect();
    let(mut first,mut count,mut sum)=(0usize,words.len(),0u64);
    while count>1 {let half=count/2;sum+=words[first+half];if side==0 {first+=half;}count-=half;}
    *out=sum+words[last as usize];true
}
