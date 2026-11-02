use std::fs;
use std::io::{self, Write};

fn push_record(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
}

fn make(path: &str) {
    let mut tape = Vec::new();
    let mut state = 173903u32;
    for n in [0usize,1,3,7,12,15,16,17,31,32,33,63,64,65,127,128,225,255,256,257,511,1024,2048,4096] {
        for period in [0,1,2,3,7,15,16,17,31,32,63,127] {
            let raw: Vec<_> = (0..n).map(|i| {
                state ^= state << 13; state ^= state >> 17; state ^= state << 5;
                if period == 0 { state as u8 } else { ((i % period)*37+11) as u8 }
            }).collect();
            let wire = lz4_flex::compress_prepend_size(&raw);
            push_record(&mut tape, &wire);
            for len in [0,1,3,4,wire.len()/2,wire.len()-1] { push_record(&mut tape, &wire[..len]); }
            for limit in [0,n.saturating_sub(1),n+1,n+8] {
                let mut changed=wire.clone();
                changed[..4].copy_from_slice(&(limit as u32).to_le_bytes());
                push_record(&mut tape, &changed);
            }
            for at in [4,5,wire.len()/2,wire.len()-1] {
                if at >= 4 && at < wire.len() {
                    for mask in [1,0x80,0xff] {
                        let mut changed=wire.clone();changed[at]^=mask;
                        push_record(&mut tape, &changed);
                    }
                }
            }
        }
    }
    for i in 0..2048 {
        let mut wire=Vec::from(((i % 512) as u32).to_le_bytes());
        for _ in 0..i%73 {
            state ^= state << 13; state ^= state >> 17; state ^= state << 5;
            wire.push(state as u8);
        }
        push_record(&mut tape,&wire);
    }
    fs::write(path,tape).unwrap();
}

fn main() {
    let args: Vec<_>=std::env::args().collect();
    if args[1]=="make" { make(&args[2]); return; }
    let tape=fs::read(&args[2]).unwrap();
    let mut input=tape.as_slice();
    let mut out=io::BufWriter::new(io::stdout().lock());
    while !input.is_empty() {
        let len=u32::from_le_bytes(input[..4].try_into().unwrap()) as usize;
        let (wire,rest)=input[4..].split_at(len);
        let (kind, data)=match lz4_flex::decompress_size_prepended(wire) {
            Ok(value) => (1u8,value),
            Err(error) => (0u8,format!("{error:?}").into_bytes()),
        };
        out.write_all(&[kind]).unwrap();
        out.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
        out.write_all(&data).unwrap();
        input=rest;
    }
}
