use std::io::{self, BufRead};

fn one(src: &[u8], prepare: bool, mode: usize, cut: usize, denied: usize) -> (usize, Option<Vec<u8>>) {
    // Inject refusals at the same physical word-owner growth sites as Vive.
    // The successful String conversion and its error are Rust's actual APIs.
    let mut attempts=0;
    let mut allocate=|| { let i=attempts; attempts+=1; i!=denied };
    if !src.is_empty() && !allocate() { return (attempts,None); }
    let mut bytes=Vec::with_capacity(src.len());
    bytes.extend_from_slice(src);
    let mut growth=0;
    if prepare {
        let next=(2*bytes.capacity()).max(8);
        if next.div_ceil(8)>bytes.capacity().div_ceil(8) && !allocate() {
            growth=1;
        } else {
            bytes.reserve_exact(next-bytes.len());
            bytes.push(255);
            bytes.truncate(src.len());
        }
    }
    let before=bytes.capacity();
    let address=bytes.as_ptr();
    let (mut tag,mut valid,mut error,mut scalar)=(0u64,0usize,0usize,u64::MAX);
    let bytes=match String::from_utf8(bytes) {
        Ok(mut text) => {
            assert_eq!(address,text.as_ptr());
            match mode {
                1 if cut<text.len() && !text.is_char_boundary(cut) => tag=1,
                1 => text.truncate(cut),
                2 => match text.pop() { Some(c) => scalar=c as u64, None => tag=2 },
                3 => text.clear(),
                _ => {}
            }
            text.into_bytes()
        }
        Err(err) => {
            tag=3;
            let issue=err.utf8_error();
            valid=issue.valid_up_to(); error=issue.error_len().unwrap_or(0);
            err.into_bytes()
        }
    };
    assert_eq!(address,bytes.as_ptr());
    let mut frame=Vec::new();
    for word in [tag,valid as u64,error as u64,scalar,before as u64,bytes.len() as u64,bytes.capacity() as u64,growth] {
        frame.extend_from_slice(&word.to_le_bytes());
    }
    frame.extend_from_slice(&bytes);
    (attempts,Some(frame))
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let parts: Vec<_>=line.split_whitespace().collect();
        let hex=parts[4];
        let src:Vec<u8>=if hex=="-" { vec![] } else {
            hex.as_bytes().chunks_exact(2).map(|p|u8::from_str_radix(std::str::from_utf8(p).unwrap(),16).unwrap()).collect()
        };
        let (attempts,frame)=one(&src,parts[0]=="1",parts[1].parse().unwrap(),parts[2].parse().unwrap(),parts[3].parse().unwrap());
        match frame {
            None => println!("0 {attempts}"),
            Some(frame) => {
                print!("1 {attempts} ");
                for b in frame { print!("{b:02x}"); }
                println!();
            }
        }
    }
}
