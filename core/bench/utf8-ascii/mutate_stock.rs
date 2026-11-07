
unsafe extern "C" {
    fn vive_ascii_case(src:*const u8, count:usize, original:*mut u8, original_len:usize,
        output:*mut u8, output_len:usize, lo:u64, hi:u64, mode:u64, full:u64,
        accepted:*mut u64, size:*mut u64, capacity:*mut u64)->bool;
    fn case_trace_begin(denied:i32);
    fn case_trace_end()->u32;
}

struct Expected {
    original: Vec<u8>,
    output: Option<Vec<u8>>,
}

fn expected(input:&[u8],lo:usize,hi:usize,mode:u64,full:bool)->Option<Expected> {
    let mut text=String::from_utf8(input.to_vec()).ok()?;
    let allocation=text.as_ptr();
    let cap=text.capacity();
    let range=if full {0..text.len()} else {lo..hi};
    let output=if mode<2 {
        if let Some(part)=text.get_mut(range) {
            if mode==0 { part.make_ascii_lowercase(); } else { part.make_ascii_uppercase(); }
            Some(text.as_bytes().to_vec())
        } else { None }
    } else {
        text.get(range).map(|part| {
            let owned=if mode==2 {part.to_ascii_lowercase()} else {part.to_ascii_uppercase()};
            if !owned.is_empty(){assert_ne!(owned.as_ptr(),text.as_ptr());}
            owned.into_bytes()
        })
    };
    assert_eq!(text.as_ptr(),allocation);
    assert_eq!(text.capacity(),cap);
    Some(Expected{original:text.into_bytes(),output})
}

fn observe(input:&[u8],lo:usize,hi:usize,mode:u64,full:bool,denied:i32,wanted:Option<&Expected>)->u32 {
    let n=input.len();
    let mut original=vec![0xa5;n+2];
    let mut output=vec![0x5a;n+2];
    let (mut accepted,mut size,mut cap)=(u64::MAX,u64::MAX,u64::MAX);
    let (ok,attempts)=unsafe {
        case_trace_begin(denied);
        let ok=vive_ascii_case(input.as_ptr(),n,original.as_mut_ptr().add(1),n,output.as_mut_ptr().add(1),n,
            lo as u64,hi as u64,mode,u64::from(full),&mut accepted,&mut size,&mut cap);
        (ok,case_trace_end())
    };
    assert_eq!(ok,wanted.is_some(),"{input:?} {lo} {hi} {mode} {denied}");
    let mut orig_expected=vec![0xa5;n+2];
    let mut out_expected=vec![0x5a;n+2];
    if let Some(e)=wanted {
        orig_expected[1..=n].copy_from_slice(&e.original);
        if let Some(bytes)=&e.output {
            out_expected[1..1+bytes.len()].copy_from_slice(bytes);
        }
        assert_eq!((accepted,size,cap),(u64::from(e.output.is_some()),e.output.as_ref().map_or(0,|p|p.len()) as u64,n as u64));
    } else {
        assert_eq!((accepted,size,cap),(u64::MAX,u64::MAX,u64::MAX));
    }
    assert_eq!(original,orig_expected);
    assert_eq!(output,out_expected);
    attempts
}

fn check(input:&[u8],lo:usize,hi:usize,mode:u64,full:bool,denials:bool)->u32 {
    let gold=expected(input,lo,hi,mode,full);
    let attempts=observe(input,lo,hi,mode,full,-1,gold.as_ref());
    let source=gold.is_some() && !input.is_empty();
    let copy=mode>=2 && gold.as_ref().and_then(|e|e.output.as_ref()).is_some_and(|b|!b.is_empty());
    assert_eq!(attempts,u32::from(source)+u32::from(copy));
    if !denials {return 0;}
    for deny in 0..=attempts {
        let original_only=Expected{original:input.to_vec(),output:None};
        let wanted=if deny==attempts {gold.as_ref()} else if deny==0 {None} else {Some(&original_only)};
        let seen=observe(input,lo,hi,mode,full,deny as i32,wanted);
        assert_eq!(seen,if deny==attempts {attempts} else {deny+1});
    }
    attempts+1
}

fn reference_cases() {
    let sources:&[&[u8]]=&[b"",b"aZ","aÉ😀q".as_bytes(),"Straße".as_bytes(),b"a[Z\x00",&[0xc0,0x80]];
    for &src in sources {
        let n=src.len();
        for (lo,hi) in [(0,n),(1,2),(2,4),(3,2),(n+1,n+1)] {
            for mode in 0..4 {for full in [false,true] {
                let normal=expected(src,lo,hi,mode,full);
                let attempts=u32::from(n>0 && normal.is_some())+
                    u32::from(mode>=2 && normal.as_ref().and_then(|x|x.output.as_ref()).is_some_and(|b|!b.is_empty()));
                for failure in 0..=attempts {
                    let only_original=Expected{original:src.to_vec(),output:None};
                    let e=match failure {0=>normal.as_ref(),1=>None,_=>Some(&only_original)};
                    let (mut a,mut b)=(vec![0xa5;n],vec![0x5a;n]);
                    let (mut accepted,mut size,mut cap)=(0,0,0);
                    if let Some(value)=e {
                        a.clone_from(&value.original);cap=n;
                        if let Some(bytes)=&value.output {accepted=1;size=bytes.len();b[..size].copy_from_slice(bytes);}
                    }
                    print!("{lo} {hi} {mode} {} {n} {failure} {} {accepted} {size} {cap}",u8::from(full),u8::from(e.is_some()));
                    for byte in src.iter().chain(&a).chain(&b){print!(" {byte}");}
                    println!();
                }
            }}
        }
    }
}

fn main(){
    if std::env::args().nth(1).as_deref()==Some("fixture") {
        let mut s=String::from("aÉbZ");
        s.get_mut(1..4).unwrap().make_ascii_uppercase();
        assert!(s.get_mut(2..3).is_none());
        let copy=s.get(1..5).unwrap().to_ascii_lowercase();
        println!("{}",s.bytes().chain([255]).chain(copy.bytes()).fold(53u64,|h,b|h.wrapping_mul(33).wrapping_add(u64::from(b))));
        return;
    }
    if std::env::args().nth(1).as_deref()==Some("reference"){reference_cases();return;}
    let mut ascii=0;let mut scalars=0;let mut ranges=0;let mut denials=0;
    for x in 0..=127u8 {
        for mode in 0..4 {for full in [false,true] {
            check(&[x],0,1,mode,full,false);ascii+=1;
        }}
    }
    for c in (0..=0x10ffff).filter_map(char::from_u32) {
        let mut bytes=[0;4];let value=c.encode_utf8(&mut bytes);
        check(value.as_bytes(),0,value.len(),u64::from(u32::from(c)%4),u32::from(c)&4!=0,false);
        scalars+=1;
    }
    for text in ["","aZ","Straße","aZéİ😀\0","@[Az`{","xÉÉabZZend"] {
        let bytes=text.as_bytes();
        for lo in 0..=bytes.len()+1 {for hi in 0..=bytes.len()+1 { for mode in 0..4 {
            check(bytes,lo,hi,mode,false,false);ranges+=1;
        }}}
        for (lo,hi) in [(0,bytes.len()),(1,2),(2,5),(usize::MAX,1)] {
            for mode in 0..4 {for full in [false,true] {
                denials+=check(bytes,lo,hi,mode,full,true);
            }}
        }
    }
    for bad in [&[0x80][..],&[0xc0,0x80],&[0xed,0xa0,0x80],&[0xf4,0x90,0x80,0x80]] {
        for mode in 0..4 {check(bad,0,0,mode,true,false);}
    }
    println!("ascii {ascii} unicode {scalars} ranges {ranges} allocation_schedules {denials} invalid_utf8 16");
}
