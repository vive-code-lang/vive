use std::{env,hint::black_box};

unsafe extern "C" {
    fn vive_mutation(data:*const u8,n:usize,out:*mut u8,cap:usize,capacity:u64,prefix:u64,
                     first:u64,stop:u64,op:u64,arg:u64,result:*mut u64)->bool;
    fn text_meter(active:u64,value:u64)->bool;
}
fn main() {
    let argv:Vec<_>=env::args().collect();
    let vals:Vec<usize>=argv[2..].iter().map(|a|a.parse().unwrap()).collect();
    let [n,cap,prefix,first,stop,op,arg]=vals[..] else {panic!()};
    let raw:Vec<u8>=(0..n).map(|i|b'A'+(i%23) as u8).collect();
    let mut out=vec![0xa5;prefix+n+16];
    let sample=if argv[1]=="rust" {
        let source=String::from_utf8(raw.clone()).unwrap();
        let part=black_box(&source[first..stop]);
        let scalar=char::from_u32(if op==1 {arg as u32} else {0}).unwrap();
        let mut text=String::with_capacity(cap);
        for _ in 0..prefix {text.push('A');}
        let text=black_box(&mut text);
        unsafe {text_meter(1,0);}
        match op {
            0=>text.push_str(part),
            1=>text.push(scalar),
            2=>text.reserve(arg),
            _=>unreachable!(),
        }
        let sample=(text.len()*33+text.capacity()) as u64;
        unsafe {text_meter(0,sample);}
        out[..text.len()].copy_from_slice(text.as_bytes());
        sample
    } else {
        let mut sample=0;
        assert!(unsafe {vive_mutation(raw.as_ptr(),n,out.as_mut_ptr(),out.len(),cap as u64,
            prefix as u64,first as u64,stop as u64,op as u64,arg as u64,&mut sample)});
        sample
    };
    let mut expected=String::with_capacity(cap);
    expected.extend(std::iter::repeat_n('A',prefix));
    match op {
        0=>expected.push_str(std::str::from_utf8(&raw[first..stop]).unwrap()),
        1=>expected.push(char::from_u32(arg as u32).unwrap()),
        2=>expected.reserve(arg),
        _=>unreachable!(),
    }
    assert_eq!(sample,(expected.len()*33+expected.capacity()) as u64);
    assert_eq!(&out[..expected.len()],expected.as_bytes());
    assert!(out[expected.len()..].iter().all(|&byte|byte==0xa5));
    let digest=out.iter().fold(sample,|h,x|h.wrapping_mul(257).wrapping_add(*x as u64));
    println!("{sample} {digest}");
}
