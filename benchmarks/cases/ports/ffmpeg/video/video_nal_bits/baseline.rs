mod range{include!("ranges.rs");}use range::*;
#[no_mangle]pub unsafe extern "C" fn rust_video_nal_bits(src:*const u8,n:usize,min:u64,skip:u64,out:*mut u64)->bool{
    if !admitted([read(src,n),result(out)]){return false;}
    let bytes=if n==0{&[]}else{std::slice::from_raw_parts(src,n)};
    let mut size=if skip==0{n}else{bytes.iter().rposition(|&v|v!=0).map_or(0,|i|i+1)};
    let mut tail=0;if size!=0 {if size as u64<=min {if min>n as u64{return false;}size=min as usize;}
        else if bytes[size-1]!=0{tail=1+bytes[size-1].trailing_zeros() as usize;}}
    if size>0xfffffff{return false;}out.write((8*size-tail) as u64);true
}
