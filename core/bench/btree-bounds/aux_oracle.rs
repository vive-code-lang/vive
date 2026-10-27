use db::index::error::Error;
use db::index::vector::store::{memory::MemoryNodeStore,VectorNodeStore};
use futures::executor::block_on;
use std::io::{self,BufRead};

fn unhex(text:&str) -> Vec<u8> {
    if text=="-" { return Vec::new(); }
    text.as_bytes().chunks_exact(2).map(|bytes|
        u8::from_str_radix(std::str::from_utf8(bytes).unwrap(),16).unwrap()).collect()
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let fields:Vec<_>=line.split_whitespace().collect();
        let rows=unhex(fields[0]);
        let prefix=unhex(fields[1]);
        let kind=fields[2].parse().unwrap();
        let mut store=MemoryNodeStore::new();
        let mut i=0;
        while i<rows.len() {
            let (tag,kn,vn)=(rows[i],rows[i+1] as usize,rows[i+2] as usize);
            i+=3;
            block_on(store.put_aux(tag,&rows[i..i+kn],&rows[i+kn..i+kn+vn])).unwrap();
            i+=kn+vn;
        }
        let full=fields.len()>3;
        let cap=if full { fields[3].parse().unwrap() } else { usize::MAX };
        let fail_at=if full { fields[4].parse().unwrap() } else { 0u64 };
        let mut out=Vec::new();
        let mut calls=0u64;
        let result=block_on(store.iterate_aux(kind,&prefix,|key,value| {
            let index=calls;
            calls+=1;
            if 2+key.len()+value.len()>cap-out.len() {return Err(Error::Other("short".into()));}
            out.push(key.len() as u8);
            out.push(value.len() as u8);
            out.extend_from_slice(key);
            out.extend_from_slice(value);
            if index==fail_at {Err(Error::Other("callback".into()))} else {Ok(())}
        }));
        let status=match result {
            Ok(())=>0,
            Err(Error::Other(message)) if message=="callback"=>1,
            Err(Error::Other(message)) if message=="short"=>2,
            other=>panic!("unexpected store outcome {other:?}"),
        };
        if full {print!("{status} {calls} {} ",out.len());}
        else {assert_eq!(status,if out.is_empty(){0}else{1});}
        if out.is_empty() {println!("-");}
        else {for b in &out {print!("{b:02x}");} println!();}
    }
}
