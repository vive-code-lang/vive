use std::hint::black_box;
use std::io::{self, Write};

extern "C" {
    fn text_meter(phase:u64, result:u64) -> bool;
    fn vive_replace(raw:*const u8, n:usize, donor:*const u8, m:usize, out:*mut u8,
                    capacity:usize, spare:u64, lo:u64, hi:u64, start:u64, stop:u64,
                    insert:u64, result:*mut u64) -> bool;
}

#[cfg(compare_cpp)]
extern "C" {
    fn cpp_replace(raw:*const u8,n:usize,donor:*const u8,m:usize,out:*mut u8,extent:usize,
                   spare:usize,lo:usize,hi:usize,start:usize,stop:usize,insert:bool,utf8:bool);
}
fn main() {
    let args:Vec<_> = std::env::args().collect();
    let [n,case,room]:[usize;3] = args[2..].iter().map(|x|x.parse().unwrap())
        .collect::<Vec<_>>().try_into().unwrap();
    let dest = "A¢中🙂".repeat(n);
    let donor = format!("X{}Y", "π😃xyAB".repeat(n));
    let half = n/2;
    let third = (n/3).max(1);
    let (insert,lo,hi,width) = match case {
        0 => (true,0,0,1),
        1 => (true,half,half,2),
        2 => (true,n,n,half),
        3 => (false,third,third+third,third),
        4 => (false,third,third+third,1),
        5 => (false,third,third+1,half+1),
        6 => (false,n-2,n-1,half+1),
        7 => (false,third,third+third,0),
        _ => unreachable!(),
    };
    let (lo,hi,width) = (10*lo,10*hi,10*width);
    let start = 1;
    let stop = start+width;
    let spare = if room==1 {10*n+20} else {0};
    let part = &donor[start..stop];
    let mut expected = dest.clone();
    expected.reserve_exact(spare);
    if insert {expected.insert_str(lo,part)} else {expected.replace_range(lo..hi,part)}
    let mut frame = vec![165;40+expected.len()+donor.len()+width+1];
    if args[1]=="rust" {
        let mut text = dest.clone();
        text.reserve_exact(spare);
        let text = black_box(&mut text);
        let part = black_box(part);
        unsafe {text_meter(1,0);}
        if insert {text.insert_str(black_box(lo),part)}
        else {text.replace_range(black_box(lo)..black_box(hi),part)}
        unsafe {text_meter(0,0);}
        for (i,w) in [0,text.len(),text.capacity(),donor.len(),part.len()].into_iter().enumerate(){
            frame[i*8..(i+1)*8].copy_from_slice(&(w as u64).to_le_bytes());
        }
        let mut pos=40;
        for bytes in [text.as_bytes(),donor.as_bytes(),part.as_bytes()]{
            frame[pos..pos+bytes.len()].copy_from_slice(bytes);
            pos+=bytes.len();
        }
    } else if args[1]=="vive" {
        let mut result=u64::MAX;
        assert!(unsafe {vive_replace(dest.as_ptr(),dest.len(),donor.as_ptr(),donor.len(),frame.as_mut_ptr(),frame.len(),
                                     spare as u64,lo as u64,hi as u64,start as u64,stop as u64,insert as u64,&mut result)});
        assert_eq!(result,0);
    } else {
        #[cfg(compare_cpp)]
        unsafe {cpp_replace(dest.as_ptr(),dest.len(),donor.as_ptr(),donor.len(),frame.as_mut_ptr(),frame.len(),
                            spare,lo,hi,start,stop,insert,args[1]=="cpp-utf8");}
        #[cfg(not(compare_cpp))]
        panic!("unknown measurement arm");
    }
    for (i,w) in [0,expected.len(),expected.capacity(),donor.len(),width].into_iter().enumerate(){
        assert_eq!(u64::from_le_bytes(frame[i*8..(i+1)*8].try_into().unwrap()),w as u64);
    }
    let mut pos=40;
    for bytes in [expected.as_bytes(),donor.as_bytes(),part.as_bytes()]{
        assert_eq!(&frame[pos..pos+bytes.len()],bytes);
        pos+=bytes.len();
    }
    assert_eq!(frame[pos],165);
    io::stdout().lock().write_all(&frame).unwrap();
}
