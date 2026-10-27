use bytes::Bytes;
use db::index::vector::store::{memory::MemoryNodeStore, VectorNodeStore};
use futures::executor::block_on;
use std::collections::BTreeMap;
use std::fs;
use std::hint::black_box;
use std::time::Instant;

extern "C" {
    #[cfg(compare_write)]
    fn vive_aux_sweep_old(rows:*const u8,nr:usize,queries:*const u8,nq:usize,out:*mut u8,no:usize,
                          passes:u64,reseek:u64,h:*mut u64)->bool;
    fn vive_aux_sweep(rows:*const u8,nr:usize,queries:*const u8,nq:usize,out:*mut u8,no:usize,
                      passes:u64,reseek:u64,h:*mut u64)->bool;
}

fn rows(mut data:&[u8]) -> impl Iterator<Item=(u8,&[u8],&[u8])> {
    std::iter::from_fn(move || {
        if data.is_empty() {return None;}
        let (tag,kn,vn)=(data[0],data[1] as usize,data[2] as usize);
        let item=(tag,&data[3..3+kn],&data[3+kn..3+kn+vn]);
        data=&data[3+kn+vn..];
        Some(item)
    })
}
fn queries(mut data:&[u8]) -> impl Iterator<Item=(u8,&[u8])> {
    std::iter::from_fn(move || {
        if data.is_empty() {return None;}
        let (tag,n)=(data[0],data[1] as usize);
        let q=(tag,&data[2..2+n]);
        data=&data[2+n..];
        Some(q)
    })
}

struct Output<'a> {data:&'a mut [u8],written:usize,calls:u64}
impl Output<'_> {
    fn visit(&mut self,k:&[u8],v:&[u8]) {
        let out=&mut self.data[self.written..self.written+2+k.len()+v.len()];
        out[0]=k.len() as u8;
        out[1]=v.len() as u8;
        out[2..2+k.len()].copy_from_slice(k);
        out[2+k.len()..].copy_from_slice(v);
        self.written+=out.len();
        self.calls+=1;
    }
    fn finish(self,h:u64)->u64 {
        let h=h.wrapping_mul(33).wrapping_add(self.calls).wrapping_mul(33).wrapping_add(self.written as u64);
        self.data[..self.written].iter().fold(h,|a,&b|a.wrapping_mul(33).wrapping_add(b.into()))
    }
}

async fn stock(records:&[u8],qs:&[u8],scratch:&mut [u8],passes:u64)->u64 {
    let mut store=MemoryNodeStore::new();
    for (tag,k,v) in rows(records) {store.put_aux(tag,k,v).await.unwrap();}
    let mut h=7;
    for _ in 0..passes {
        for (tag,prefix) in queries(qs) {
            let mut output=Output{data:scratch,written:0,calls:0};
            store.iterate_aux(tag,prefix,|k,v| {output.visit(k,v);Ok(())}).await.unwrap();
            h=output.finish(h);
        }
    }
    h
}
fn direct(records:&[u8],qs:&[u8],scratch:&mut [u8],passes:u64)->u64 {
    let mut tree=BTreeMap::new();
    for (tag,k,v) in rows(records) {tree.insert((tag,k.to_vec()),Bytes::copy_from_slice(v));}
    let mut h=7;
    for _ in 0..passes {
        for (tag,prefix) in queries(qs) {
            let mut output=Output{data:scratch,written:0,calls:0};
            for ((kind,key),v) in tree.range((tag,prefix.to_vec())..) {
                if *kind!=tag || !key.starts_with(prefix) {break;}
                output.visit(key,v);
            }
            h=output.finish(h);
        }
    }
    h
}
fn main() {
    let args:Vec<_>=std::env::args().collect();
    let records=fs::read(&args[2]).unwrap();
    let qs=fs::read(&args[3]).unwrap();
    let mut scratch=vec![0;args[4].parse().unwrap()];
    let passes=args[5].parse().unwrap();
    let reps:u64=args[6].parse().unwrap();
    let expected:u64=args[7].parse().unwrap();
    let mut run=|| match args[1].as_str() {
        "range"|"reseek"|"forward"=>{
            let mut h=0;
            let ok=unsafe{vive_aux_sweep(records.as_ptr(),records.len(),qs.as_ptr(),qs.len(),
                         scratch.as_mut_ptr(),scratch.len(),passes,if args[1]=="forward"{2}else{(args[1]=="reseek") as u64},&mut h)};
            assert!(ok);h
        }
        #[cfg(compare_write)]
        "old-range"|"old-reseek"=>{
            let mut h=0;
            let ok=unsafe{vive_aux_sweep_old(records.as_ptr(),records.len(),qs.as_ptr(),qs.len(),
                             scratch.as_mut_ptr(),scratch.len(),passes,(args[1]=="old-reseek") as u64,&mut h)};
            assert!(ok);h
        }
        "store"=>block_on(stock(&records,&qs,&mut scratch,passes)),
        "direct"=>direct(&records,&qs,&mut scratch,passes),
        arm=>panic!("unknown arm {arm}"),
    };
    assert_eq!(run(),expected);
    let begin=Instant::now();
    let mut total=0u64;
    for _ in 0..reps {total=total.wrapping_add(black_box(run()));}
    let ns=begin.elapsed().as_nanos();
    assert_eq!(total,expected.wrapping_mul(reps));
    println!("{ns} {total}");
}
