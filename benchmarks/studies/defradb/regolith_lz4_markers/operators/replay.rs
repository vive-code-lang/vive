use std::fs;
use std::hint::black_box;
use std::io::{self, Write};
use std::path::PathBuf;

unsafe extern "C" { fn measure_start(); fn measure_stop(); }

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut paths: Vec<PathBuf> = fs::read_dir(&args[1]).unwrap().map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "lz4")).collect();
    paths.sort();
    assert!(!paths.is_empty());
    let tape: Vec<_> = paths.iter().map(|p| (fs::read(p).unwrap(),fs::read(p.with_extension("raw")).unwrap())).collect();
    if args[2] == "neighbors" {
        let mut out=io::BufWriter::new(io::stdout().lock());
        for (wire, _) in &tape {
            for len in [0,1,3,4,wire.len()/2,wire.len()-1,wire.len()] {
                let (kind, data) = match lz4_flex::decompress_size_prepended(&wire[..len]) {
                    Ok(data) => (1u8,data),
                    Err(err) => (0u8,format!("{err:?}").into_bytes()),
                };
                out.write_all(&[kind]).unwrap();
                out.write_all(&(data.len() as u64).to_le_bytes()).unwrap();
                out.write_all(&data).unwrap();
            }
        }
        return;
    }
    let mut actual=Vec::with_capacity(tape.len());
    unsafe { measure_start() };
    for (wire,_) in &tape {
        actual.push(lz4_flex::decompress_size_prepended(black_box(wire)).unwrap());
    }
    unsafe { measure_stop() };
    let mut output_bytes=0usize;
    for (bytes,(_,expected)) in actual.iter().zip(&tape) {
        assert_eq!(bytes,expected);
        output_bytes+=bytes.len();
    }
    println!("{} original Regolith LZ4 blocks, {} decoded bytes", tape.len(),output_bytes);
}
