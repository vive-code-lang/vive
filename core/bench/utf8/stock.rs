use std::{env, fs, io::{BufWriter, Write}};
fn main() {
    let input=fs::read(env::args().nth(1).unwrap()).unwrap();
    let file=fs::File::create(env::args().nth(2).unwrap()).unwrap();
    let mut output=BufWriter::new(file);
    let mut samples=BufWriter::new(fs::File::create(env::args().nth(3).unwrap()).unwrap());
    let mut rest=&input[..];
    let (mut total,mut valid,mut owned)=(0_usize,0_usize,0_usize);
    while !rest.is_empty() {
        let len=rest[0] as usize;
        let exercise=rest[1]!=0;
        let bytes=&rest[2..2+len];
        rest=&rest[2+len..];
        let sample=(exercise && total%19==0) || total%36017==0;
        let (code,mask)=match std::str::from_utf8(bytes) {
            Ok(view)=>{
                valid+=1;
                let mut mask=0_u64;
                if exercise || sample {
                    let string=String::from_utf8(bytes.to_owned()).unwrap();
                    assert_eq!(string.as_bytes(),bytes);
                    assert_eq!(string.is_empty(),view.is_empty());
                    for i in 0..=len { if string.is_char_boundary(i) {mask|=1<<i;} }
                }
                ((len as u64)<<3,mask)
            }
            Err(error)=>{
                if exercise { let other=String::from_utf8(bytes.to_owned()).unwrap_err();
                    assert_eq!(other.utf8_error(),error);assert_eq!(other.into_bytes(),bytes); }
                (((error.valid_up_to() as u64)<<3)+1+error.error_len().unwrap_or(0) as u64,0)
            }
        };
        if sample {
            write!(samples,"{code} {mask}").unwrap();
            for byte in bytes {write!(samples," {byte}").unwrap();}
            writeln!(samples).unwrap();
        }
        output.write_all(&code.to_le_bytes()).unwrap();
        output.write_all(&mask.to_le_bytes()).unwrap();
        total+=1;owned+=exercise as usize;
    }
    println!("{total} inputs, {valid} valid, {owned} owned Rust controls");
}
