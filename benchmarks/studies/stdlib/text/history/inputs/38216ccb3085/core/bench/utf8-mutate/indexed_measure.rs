use std::hint::black_box;
extern "C" {
    fn text_meter(phase:u64, sample:u64) -> bool;
    fn vive_indexed(raw:*const u8,n:usize,out:*mut u8,extent:usize,extra:u64,keep:u64,
                    op:u64,arg:u64,lo:u64,hi:u64,result:*mut u64) -> bool;
}
fn main() {
    let args:Vec<String> = std::env::args().collect();
    let [repeats, spare, op, point, arg]:[usize;5] =
        args[2..].iter().map(|v|v.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap();
    let original = "A¢中🙂".repeat(repeats);
    let raw = original.as_bytes();
    let lo = match point {0 => 0, 1 => 10*(repeats/2)+3, 2 => if op==5 {raw.len()} else {raw.len()-4}, _ => 1};
    let hi = if op==7 {lo+original[lo..].chars().next().unwrap().len_utf8()} else {0};
    let ch=char::from_u32(arg as u32).unwrap();
    let mut frame = vec![0xa5u8;raw.len()+48];
    let mut expected = original.clone();
    expected.reserve_exact(spare);
    let mut returned=0u64;
    match op {
        5 => { expected.insert(lo,ch); returned=ch as u64; },
        6 => { returned=expected.remove(lo) as u64; },
        7 => expected.replace_range(lo..hi,""),
        _ => unreachable!(),
    }
    if args[1]=="rust" {
        let mut text=original.clone();
        text.reserve_exact(spare);
        let text=black_box(&mut text);
        let actual;
        unsafe {text_meter(1,0);}
        match op {
            5 => {text.insert(black_box(lo),black_box(ch));actual=ch as u64;},
            6 => {actual=text.remove(black_box(lo)) as u64;},
            7 => {text.replace_range(black_box(lo)..black_box(hi),"");actual=0;},
            _ => unreachable!(),
        }
        unsafe {text_meter(0,actual);}
        for (i,word) in [0,text.len() as u64,text.capacity() as u64,actual].into_iter().enumerate() {
            frame[8*i..8*i+8].copy_from_slice(&word.to_le_bytes());
        }
        frame[32..32+text.len()].copy_from_slice(text.as_bytes());
    } else {
        let mut out=u64::MAX;
        assert!(unsafe {vive_indexed(raw.as_ptr(),raw.len(),frame.as_mut_ptr(),frame.len(),spare as u64,
                                    raw.len() as u64,op as u64,arg as u64,lo as u64,hi as u64,&mut out)});
        assert_eq!(out,0);
    }
    for (i,expected_word) in [0,expected.len() as u64,expected.capacity() as u64,returned].into_iter().enumerate() {
        assert_eq!(u64::from_le_bytes(frame[8*i..8*i+8].try_into().unwrap()),expected_word);
    }
    assert_eq!(&frame[32..32+expected.len()],expected.as_bytes());
    assert!(frame[32+expected.len()..].iter().all(|&v|v==0xa5));
    print!("{} ",returned);
    for x in frame {print!("{x:02x}");}
    println!();
}
