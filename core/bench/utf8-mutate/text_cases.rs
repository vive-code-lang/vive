use std::io::{self,BufRead};

pub fn run(case:impl Fn([u64;4],&[u8])->(usize,Option<Vec<u8>>)) {
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let fields:Vec<_>=line.split_whitespace().collect();
        let args=std::array::from_fn(|i|fields[i].parse().unwrap());
        let raw=if fields[4]=="-" {vec![]} else {
            fields[4].as_bytes().chunks_exact(2)
                .map(|p|u8::from_str_radix(std::str::from_utf8(p).unwrap(),16).unwrap()).collect()
        };
        let (attempts,frame)=case(args,&raw);
        match frame {
            None=>println!("0 {attempts}"),
            Some(data)=>{print!("1 {attempts} ");for b in data {print!("{b:02x}");}println!();}
        }
    }
}
