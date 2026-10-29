#[cfg(sort_window)]
extern "C" {fn sort_clock_begin(point:u64)->bool;fn sort_clock_end(point:u64)->bool;}
#[no_mangle]
pub unsafe extern "C" fn vive_sort_case(n:u64,cut:u64,half:u64,shape:u64,out:*mut u64)->bool {
    let mut values:Vec<u64>=(0..n).map(|i| match shape {0=>i,1=>n-i,2=>(i*11939+17)%97,
        3=>{let x=(i^(i>>30)).wrapping_mul(13_787_848_793_156_543_929);let y=(x^(x>>27)).wrapping_mul(10_723_151_780_598_845_931);y^(y>>31)},
        _=>match i&31{0 if i+1<n=>i+1,1=>i-1,_=>i}}).collect();
    if cut>n {return false;}
    let (left,right)=values.split_at_mut(cut as usize);
    let chosen=if half==0 {left} else {right};
    #[cfg(sort_window)] sort_clock_begin(cut);
    if cfg!(descending) {chosen.sort_unstable_by(|a,b| b.cmp(a))} else {chosen.sort_unstable_by(|a,b| a.cmp(b))}
    #[cfg(sort_window)] sort_clock_end(cut);
    *out=values.into_iter().rev().fold(7u64,|h,v|h.wrapping_mul(33).wrapping_add(v));
    true
}
