mod order_inputs;
use std::hint::black_box;
#[cfg(vive_clock)]
mod api { include!(env!("VIVE_HOST_OWNED_API")); }
#[cfg(vive_clock)]
use api::{Call,Words};

unsafe extern "C" {
    fn sort_clock_begin(cut:u64)->bool;
    fn sort_clock_end(cut:u64)->bool;
}

fn key(word:u64,reverse:bool)->u64 {
    let rank=word >> 32;
    if reverse {!rank} else {rank}
}

#[cfg(vive_clock)]
fn accepted<O,E,I>(call:Call<O,E,I>)->O {
    match call { Call::Success(result)=>result,_=>panic!("unexpected cached sort refusal") }
}

#[cfg(vive_clock)]
fn sorted(input:&[u64],cut:usize,reverse:bool)->Vec<u64> {
    let (_,mut words)=accepted(Words::create(input.len() as u64));
    for &word in input { accepted(words.push(word)); }
    let words=black_box(&mut words);
    unsafe {sort_clock_begin(cut as u64);}
    black_box(accepted(words.cached_child(cut as u64,1,reverse as u64)));
    unsafe {sort_clock_end(cut as u64);}
    let mut output:Vec<_>=(0..input.len()).map(|_|accepted(words.pop()).0).collect();
    output.reverse();
    output
}

#[cfg(not(vive_clock))]
fn sorted(input:&[u64],cut:usize,reverse:bool)->Vec<u64> {
    let mut words=input.to_vec();
    let words=black_box(&mut words);
    unsafe {sort_clock_begin(cut as u64);}
    let child=&mut words[cut..];
    #[cfg(cached_trace)]
    let mut calls=0usize;
    child.sort_by_cached_key(|&word|{
        #[cfg(cached_trace)]
        {calls+=1;}
        key(word,reverse)
    });
    black_box(child);
    unsafe {sort_clock_end(cut as u64);}
    #[cfg(cached_trace)]
    std::fs::write(std::env::var("VIVE_CACHED_COUNT").unwrap(),calls.to_string()).unwrap();
    std::mem::take(words)
}

#[unsafe(no_mangle)]
pub extern "C" fn vive_sort_case(n:u64,cut:u64,reverse:u64,shape:u64,result:&mut u64)->bool {
    let (n,cut,reverse)=(n as usize,cut as usize,reverse!=0);
    let input:Vec<_>=(0..n).map(|i|(order_inputs::value(i,n,shape)<<32) | i as u64).collect();
    let actual=sorted(&input,cut,reverse);
    let mut expected=input;
    expected[cut..].sort_by_key(|&word|key(word,reverse));
    assert_eq!(actual,expected);
    #[cfg(cached_trace)]
    {
        let bytes:Vec<_>=actual.iter().flat_map(|word|word.to_le_bytes()).collect();
        std::fs::write(std::env::var("VIVE_CACHED_OUTPUT").unwrap(),bytes).unwrap();
    }
    *result=actual.into_iter().fold(7u64,|h,v|h.wrapping_mul(33).wrapping_add(v));
    true
}
