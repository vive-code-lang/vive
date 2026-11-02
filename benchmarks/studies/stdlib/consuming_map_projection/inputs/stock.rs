use std::hash::BuildHasherDefault;
use std::collections::{HashMap,BTreeMap};
#[path = "HASHER_PATH"] mod word_hash;
type Item=Box<[u64;2]>;
#[cfg(hash_table)] type Table=HashMap<Item,Item,BuildHasherDefault<word_hash::WordHash>>;
#[cfg(not(hash_table))] type Table=BTreeMap<Item,Item>;
fn resident(id:u64)->Item {Box::new([id,id^90])}

#[no_mangle]
pub extern "C" fn prepare(n:u64,reserve:u64,prune:u64)->*mut Option<Table> {
    #[cfg(hash_table)] let mut table=Table::with_capacity_and_hasher(reserve as usize,Default::default());
    #[cfg(not(hash_table))] let mut table={let _=reserve;Table::new()};
    for i in 0..n {table.insert(resident(4*i+1),resident(4*i+2));}
    if prune!=0 {for i in 0..n {if i%4!=0 {table.remove(&resident(4*i+1));}}}
    Box::into_raw(Box::new(Some(table)))
}

fn traverse<I:ExactSizeIterator<Item=Item>>(mut iter:I,limit:u64,buf:&mut[u8],mut next:impl FnMut(&mut I,u64)->Option<Item>)->(u64,u64,u64) {
    let mut first=None;
    let mut rows=0;
    let mut dst=buf.chunks_exact_mut(24);
    while rows<limit {
        let Some(item)=next(&mut iter,rows) else {break};
        let slot=dst.next().unwrap();
        slot[..8].copy_from_slice(&item[0].to_le_bytes());
        slot[8..16].copy_from_slice(&item[1].to_le_bytes());
        slot[16..24].copy_from_slice(&(iter.len() as u64).to_le_bytes());
        if rows==0 {first=Some(item);}
        rows+=1;
    }
    let left=iter.len() as u64;
    drop(iter);
    (rows,left,first.map_or(u64::MAX,|item|item[0]))
}

#[no_mangle]
pub unsafe extern "C" fn scan(state:&mut Option<Table>,pattern:u64,limit:u64,out:*mut u8,cap:usize,rows:&mut u64,left:&mut u64,held:&mut u64)->i32 {
    let table=state.take().unwrap();
    let dst=std::slice::from_raw_parts_mut(out,cap);
    #[cfg(keys)] let iter=table.into_keys();
    #[cfg(not(keys))] let iter=table.into_values();
    #[cfg(hash_table)] let result={let _=pattern;traverse(iter,limit,dst,|i,_|i.next())};
    #[cfg(not(hash_table))] let result=traverse(iter,limit,dst,|i,n| if pattern.rotate_right(n as u32)&1!=0 {i.next_back()} else {i.next()});
    (*rows,*left,*held)=result;
    1
}

#[no_mangle]
pub unsafe extern "C" fn release_map(state:*mut Option<Table>) {drop(Box::from_raw(state));}
