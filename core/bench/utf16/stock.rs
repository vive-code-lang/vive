use std::convert::TryFrom;
use std::env;

unsafe extern "C" {
    fn vive_utf16_sample(n: u64, a: u64, b: u64, c: u64, d: u64, lossy: u64,
        valid: *mut u64, len: *mut u64, lo: *mut u64, hi: *mut u64, count: *mut u64,
        units: *mut u64, hints: *mut u64) -> bool;
    fn vive_scalar_wire(code: u64, wire: *mut u64, width: *mut u64) -> bool;
    fn utf16_test_begin(deny: i32);
    fn utf16_test_end() -> u32;
    fn utf16_input_bytes() -> usize;
}

fn expected(input: &[u64], lossy: bool) -> [u64; 7] {
    let Ok(units) = input.iter().copied().map(u16::try_from).collect::<Result<Vec<_>,_>>() else {
        return [0; 7];
    };
    let text = if lossy {
        String::from_utf16_lossy(&units)
    } else if let Ok(text) = String::from_utf16(&units) {
        text
    } else {
        return [0; 7];
    };
    let mut result = [1, text.len() as u64, 0, 0, 0, 0, 0];
    for (i, &byte) in text.as_bytes().iter().enumerate() {
        result[2 + i/8] |= u64::from(byte) << (8*(i%8));
    }
    let mut iter = text.encode_utf16();
    loop {
        let (lo, hi) = iter.size_hint();
        result[6] = (result[6] << 8) | ((lo as u64) << 4) | hi.unwrap() as u64;
        let mut clone = iter.clone();
        let next = iter.next();
        assert_eq!(next, clone.next());
        let Some(value) = next else { break };
        result[5] |= u64::from(value) << (16*result[4]);
        result[4] += 1;
    }
    result
}

fn native(input: &[u64], lossy: bool, deny: i32) -> (bool, [u64; 7], u32) {
    let mut packed = [0; 4];
    packed[..input.len()].copy_from_slice(input);
    let [a,b,c,d] = packed;
    let mut out = [u64::MAX; 7];
    let [valid,len,lo,hi,count,units,hints] = &mut out;
    unsafe {
        utf16_test_begin(deny);
        let ok = vive_utf16_sample(input.len() as u64,a,b,c,d,lossy as u64,valid,len,lo,hi,count,units,hints);
        let calls = utf16_test_end();
        assert_eq!(utf16_input_bytes(), input.len() * std::mem::size_of::<u16>());
        if !ok { assert_eq!(out,[u64::MAX;7]); }
        (ok,out,calls)
    }
}

fn check(input: &[u64], lossy: bool) -> u32 {
    let (ok,seen,calls)=native(input,lossy,-1);
    assert!(ok);
    assert_eq!(seen,expected(input,lossy),"{input:?} lossy={lossy}");
    calls
}

fn check_wire(code:u64, value:Option<char>) {
    let (mut wire,mut width)=(u64::MAX,u64::MAX);
    let ok=unsafe {vive_scalar_wire(code,&mut wire,&mut width)};
    assert_eq!(ok,value.is_some());
    if let Some(ch)=value {
        let mut buf=[0u8;8];
        let n=ch.encode_utf8(&mut buf[..4]).len();
        assert_eq!((wire,width),(u64::from_be_bytes(buf),n as u64));
    } else {
        assert_eq!((wire,width),(u64::MAX,u64::MAX));
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.first().is_some_and(|x| x=="oracle") {
        let lossy=args[1]=="1";
        let input:Vec<_>=args[2..].iter().map(|x|x.parse::<u64>().unwrap()).collect();
        println!("{}",expected(&input,lossy).into_iter().fold(0u64,|a,b|a.wrapping_mul(33).wrapping_add(b)));
        return;
    }
    let mut scalars=0;
    let mut one_unit=0;
    let mut mixed=0;
    let mut denials=0;
    let mut refused=0;
    for c in (0..=0x10ffff).filter_map(char::from_u32) {
        check_wire(u64::from(u32::from(c)),Some(c));
        let mut units=[0;2];
        let encoded=c.encode_utf16(&mut units);
        let input=[u64::from(encoded[0]),u64::from(*encoded.get(1).unwrap_or(&0))];
        check(&input[..encoded.len()],false);
        scalars+=1;
    }
    for surrogate in 0xd800..=0xdfff {
        check_wire(surrogate,None);
        check(&[surrogate], false);
    }
    check_wire(0x110000,None);
    check_wire(u64::MAX,None);
    for x in 0..=65535 {
        check(&[x],true);
        one_unit+=1;
    }
    let domain=[0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0xffff];
    for lossy in [false,true] {
        check(&[],lossy);
        mixed+=1;
        for &a in &domain {
            for &b in &domain {
                check(&[a,b],lossy);
                mixed+=1;
                for &c in &domain {
                    check(&[a,b,c],lossy);
                    mixed+=1;
                    for &d in &domain {
                        check(&[a,b,c,d],lossy);
                        mixed+=1;
                    }
                }
            }
        }
        for input in [&[][..], &[65536], &[u64::MAX], &[0xd800], &[0xdc00,65], &[0xd800,0xd801,0xdc00],
                      &[65,66,67,68], &[0x800,0x801,0x802,0x803], &[0xdbff,0xdfff,0xd800,65]] {
            let attempts=check(input,lossy);
            let gold=expected(input,lossy);
            for deny in 0..=attempts {
                let (ok,out,calls)=native(input,lossy,deny as i32);
                if deny==attempts {
                    assert!(ok); assert_eq!(out,gold);
                } else {
                    assert_eq!(calls,deny+1);
                    if deny==0 {
                        assert!(!ok);
                    } else {
                        assert!(ok);
                        assert_eq!(out,[0;7]);
                    }
                    refused+=(!ok || gold[0]==1) as u32;
                }
                denials+=1;
            }
        }
    }
    println!("scalars {scalars} single_lossy {one_unit} strict_surrogates 2048 scalar_wires 1114114 mixed {mixed} allocation_schedules {denials} observed_refusals {refused}");
}
