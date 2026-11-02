mod order_inputs;
extern "C" { fn slice_clock_elapsed(reset:u64,out:&mut u64)->bool; fn rotation_meter(active:u64)->bool; }
#[no_mangle]
pub extern "C" fn vive_bound_select(n:usize,cut:usize,shape:u64,rank:usize,out:&mut u64)->bool {
    if n==usize::MAX { return unsafe {slice_clock_elapsed(cut as u64,out)}; }
    let mut data:Vec<_>=(0..n).map(|i|order_inputs::value(i,n,shape)).collect();
    let (prefix,child)=data.split_at_mut(cut);
    unsafe {rotation_meter(1);}
    let (low,pivot,high)=child.select_nth_unstable_by(rank,|a,b|a.cmp(b));
    unsafe {rotation_meter(0);}
    let mix=|h:u64,x:u64|h.wrapping_mul(33).wrapping_add(x);
    let seed=prefix.iter().rev().copied().fold(7,mix);
    let halves=|items:&[u64]|items.iter().fold((0u64,0u64),|(sum,xor),&v|(sum.wrapping_add(v),xor^v));
    let (ls,lx)=halves(low);let (hs,hx)=halves(high);
    *out=[ls,lx,*pivot,hs,hx].into_iter().fold(seed,mix);
    true
}
