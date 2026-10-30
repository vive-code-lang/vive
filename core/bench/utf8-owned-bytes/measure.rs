use std::{env, hint::black_box};

unsafe extern "C" {
    fn vive_text(src:*const u8,n:usize,dst:*mut u8,cap:usize,action:u64,cut:u64,out:*mut u64)->bool;
    fn vive_raw_now(src:*const u8,n:usize,out:*mut u64)->bool;
    fn vive_raw_before(src:*const u8,n:usize,out:*mut u64)->bool;
    fn text_meter(active:u64,sample:u64)->bool;
}

fn validation(err: std::str::Utf8Error) -> u64 {
    (err.valid_up_to() as u64)*8+err.error_len().unwrap_or(0) as u64+1
}
fn stock(raw:&[u8],dst:&mut [u8],action:u64,cut:usize)->u64 {
    if action==5 {
        unsafe { text_meter(1,0); }
        let code=std::str::from_utf8(black_box(raw)).map_or_else(validation,|s|s.len() as u64*8);
        unsafe { text_meter(0,code); }
        return code;
    }
    let bytes=black_box(raw.to_vec());
    if action==0 {
        unsafe { text_meter(1,0); }
        let result=String::from_utf8(bytes);
        let code=result.as_ref().map_or_else(|e|validation(e.utf8_error()),|s|s.len() as u64*8);
        unsafe { text_meter(0,code); }
        let data=result.map_or_else(|e|e.into_bytes(),String::into_bytes);
        dst[..data.len()].copy_from_slice(&data);
        return code;
    }
    let mut text=black_box(String::from_utf8(bytes).unwrap());
    unsafe { text_meter(1,0); }
    if action==1 {
        let data=text.into_bytes();
        let code=data.len() as u64;
        unsafe { text_meter(0,code); }
        dst[..data.len()].copy_from_slice(&data);
        return code;
    }
    let code=match action {
        2 if cut < text.len() && !text.is_char_boundary(cut) => text.len() as u64*2+1,
        2 => { text.truncate(cut); text.len() as u64*2 }
        3 => text.pop().map_or(u64::MAX,|c|c as u64),
        4 => { text.clear(); text.len() as u64*2 }
        _ => unreachable!(),
    };
    unsafe { text_meter(0,code); }
    dst[..text.len()].copy_from_slice(text.as_bytes());
    code
}

fn main() {
    let argv:Vec<_>=env::args().collect();
    let n:usize=argv[2].parse().unwrap();
    let shape=&argv[3];let action=argv[4].parse().unwrap();
    let motif:&[u8]=match shape.as_str() {
        "two"=>b"\xc3\xb1", "mixed"=>"A¢B🙂星éCDE".as_bytes(), _=>b"A"
    };
    let mut raw:Vec<u8>=motif.iter().copied().cycle().take(n).collect();
    if n>0 && shape=="invalid-last" {raw[n-1]=255;}
    if n>0 && shape=="invalid-first" {raw[0]=255;}
    if n>=2 && shape=="truncated" {raw[n-2..].copy_from_slice(&[0xf0,0x90]);}
    let cut=n/2;
    let mut dst=vec![0xa5;n];
    let code=match argv[1].as_str() {
        "rust" => stock(&raw,&mut dst,action,cut),
        "vive"|"previous" => {
            let mut value=0;
            let ok=unsafe {
                if action==5 {
                    (if argv[1]=="vive" {vive_raw_now} else {vive_raw_before})(raw.as_ptr(),n,&mut value)
                } else {vive_text(raw.as_ptr(),n,dst.as_mut_ptr(),n,action,cut as u64,&mut value)}
            };
            assert!(ok);value
        }
        _=>unreachable!(),
    };
    let digest=dst.iter().fold(code,|a,b|a.wrapping_mul(257).wrapping_add(*b as u64));
    println!("{code} {digest}");
}
