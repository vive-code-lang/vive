include!("qoi.rs");
#[no_mangle]pub unsafe extern "C" fn rust_video_qoi_encode(s:*const u8,n:usize,d:*mut u8,cap:usize,w:u64,h:u64,out:*mut u64)->bool{
    if !admitted([read(s,n),write(d,cap),result(out)]){return false;}
    let src=if n==0{&[]}else{std::slice::from_raw_parts(s,n)};
    let dst=if cap==0{&mut[]}else{std::slice::from_raw_parts_mut(d,cap)};
    if let Some(v)=encode(src,dst,w,h){out.write(v as u64);true}else{false}
}
