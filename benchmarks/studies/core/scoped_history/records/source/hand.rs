#![allow(clippy::missing_safety_doc)]
fn valid(p:usize,n:usize)->bool{n==0 || (p!=0 && n-1<=usize::MAX-p)}
fn separate(a:usize,n:usize,b:usize,m:usize)->bool{
    if n==0 || m==0{return true}
    let width=n.wrapping_add(m-1);
    width>=n && b.wrapping_add(m-1).wrapping_sub(a)>=width
}
#[no_mangle]
pub unsafe extern "C" fn rust_links(p:*const u8,n:usize,r:*mut u64)->bool{
    if !valid(r as usize,8)||!valid(p as usize,n)||!separate(p as usize,n,r as usize,8){return false}
    r.write(u64::from(n!=0 && n%12==0));true
}
unsafe fn value<const MODE:usize>(p:*const u8,n:usize,q:*const u8,m:usize,pos:u64,lim:u64,r:*mut u64)->bool{
    if !valid(r as usize,8)||!valid(p as usize,n)||!separate(p as usize,n,r as usize,8)||!valid(q as usize,m)||!separate(q as usize,m,r as usize,8){return false}
    if pos>=lim {r.write(if MODE==2{177}else{1});return true;}
    let start=(pos as usize).min(n);let tail=n-start;let need=1+(lim-1-pos)/6;let fit=tail as u64/6;
    if need<=fit && MODE<2 {r.write(1);return true;}
    let stop=need.min(fit) as usize*6;
    if need>fit && tail-stop>=2 {
        r.write(u16::from_be(p.add(start+stop).cast::<u16>().read_unaligned()) as u64);
    }else if need>fit && MODE==1 {r.write(pos+stop as u64);}
    else if stop==0 {r.write(177);}
    else {r.write(u32::from_le(p.add(start+stop-4).cast::<u32>().read_unaligned()) as u64);}
    true
}
macro_rules! field{($name:ident,$kind:literal)=>{
    #[no_mangle] pub unsafe extern "C" fn $name(p:*const u8,n:usize,q:*const u8,m:usize,pos:u64,lim:u64,r:*mut u64)->bool{
        value::<$kind>(p,n,q,m,pos,lim,r)
    }
}}
field!(rust_last_field,0);field!(rust_root_partial,1);field!(rust_last_record,2);
