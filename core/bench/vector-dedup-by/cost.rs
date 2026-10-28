#![deny(unsafe_code)]
#[cfg(owned)]
type Item=Box<[u64]>;
#[cfg(not(owned))]
type Item=u64;
#[cfg(owned)]
fn make(tag:u64)->Item { Box::from([tag,tag^90]) }
#[cfg(not(owned))]
fn make(tag:u64)->Item { tag }
#[cfg(owned)]
fn tag(x:&Item)->u64 { x[0] }
#[cfg(not(owned))]
fn tag(x:&Item)->u64 { *x }
#[cfg(owned)]
fn touch(x:&mut Item)->u8 {
    x[0]=x[0].wrapping_add(256);
    x[1]=x[0]^90;
    x[0] as u8
}
#[cfg(not(owned))]
fn touch(x:&mut Item)->u8 { *x=x.wrapping_add(256); *x as u8 }

#[allow(unsafe_code)]
#[cfg_attr(markers,no_mangle)]
#[cfg_attr(markers,inline(never))]
#[cfg_attr(not(markers),inline(always))]
fn xatu_dedup_region(vec:&mut Vec<Item>,method:u64)->u64 {
    let mut calls=0;
    if method==0 {
        vec.dedup_by(|later,earlier| { calls+=1; let a=touch(later); a==touch(earlier) });
    } else {
        vec.dedup_by_key(|item| { calls+=1; touch(item) });
    }
    calls
}

#[allow(unsafe_code)]
#[no_mangle]
#[inline(never)]
pub extern "C" fn rust_dedup_work(n:u64,shape:u64,method:u64,spare:u64,result:&mut u64)->bool {
    let mut vec=Vec::with_capacity((n+spare) as usize);
    for i in 0..n {
        vec.push(make(match shape { 0=>i,1=>0,2=>i/4,_=>i&1 }));
    }
    let mut h=xatu_dedup_region(&mut vec,method)+231;
    while let Some(x)=vec.pop() { h=h.wrapping_mul(33).wrapping_add(tag(&x)); }
    *result=h;
    true
}
