use std::str;

unsafe extern "C" {
    fn vive_ascii_pair(a: *const u8, an: usize, b: *const u8, bn: usize,
        a0:u64, a1:u64, b0:u64, b1:u64, alias:u64, out:*mut u64)->bool;
    fn ascii_begin();
    fn ascii_end()->u32;
}

fn wanted(a:&[u8],b:&[u8],ax:(usize,usize),bx:(usize,usize),alias:bool)->Option<u64> {
    str::from_utf8(a).ok().zip(str::from_utf8(b).ok()).and_then(|(x,y)| {
        x.get(ax.0..ax.1).zip((if alias {x} else {y}).get(bx.0..bx.1))
    }).map(|(x,y)| 4*u64::from(x.is_ascii()) + 2*u64::from(y.is_ascii()) + u64::from(x.eq_ignore_ascii_case(y)))
}

fn run(a:&[u8], b:&[u8], ax:(usize,usize), bx:(usize,usize), alias:bool) {
    let gold=wanted(a,b,ax,bx,alias);
    let mut seen=u64::MAX;
    unsafe {
        ascii_begin();
        let ok=vive_ascii_pair(a.as_ptr(),a.len(),b.as_ptr(),b.len(),ax.0 as u64,ax.1 as u64,bx.0 as u64,bx.1 as u64,alias as u64,&mut seen);
        let _=ascii_end();
        assert_eq!(ok, gold.is_some());
        assert_eq!(seen,gold.unwrap_or(u64::MAX),"{a:?} {b:?} {ax:?} {bx:?}");
    }
}

fn full(a:&str,b:&str){run(a.as_bytes(),b.as_bytes(),(0,a.len()),(0,b.len()),false);}
fn main() {
    if std::env::args().nth(1).as_deref()==Some("fixture") {
        let s="AaÉ".as_bytes();
        println!("{}",8*wanted(s,s,(0,1),(1,2),true).unwrap()+wanted(s,s,(2,4),(0,1),true).unwrap());
        return;
    }
    if std::env::args().nth(1).as_deref()==Some("reference") {
        let inputs:&[(&[u8],&[u8])]=&[(b"",b""),(b"aAZ",b"Aaz"),("ÀAB😀".as_bytes(),"àab😀".as_bytes()),(b"ABCDEFGHxyz",b"abcdefghXYZ"),(&[0xff],b"a"),(b"ok",&[0xc0,0x80])];
        for &(a,b) in inputs {
            for ((a0,a1),(b0,b1)) in [((0,a.len()),(0,b.len())),((0,0),(0,0)),((1,2),(1,2)),((1,a.len()),(1,b.len())),((2,4),(2,4))] {
                for alias in [false,true] {
                    let out=wanted(a,b,(a0,a1),(b0,b1),alias).unwrap_or(8);
                    print!("{out} {a0} {a1} {b0} {b1} {} {} {}",u8::from(alias),a.len(),b.len());
                    for x in a.iter().chain(b) { print!(" {x}"); }
                    println!();
                }
            }
        }
        return;
    }
    let mut pairs=0; let mut lanes=0; let mut windows=0; let mut scalars=0;
    let singles:Vec<String>=(0..=255).map(|x|char::from_u32(x).unwrap().to_string()).collect();
    for a in &singles { for b in &singles {full(a,b);pairs+=1;} }
    for ch in (0..=0x10ffff).filter_map(char::from_u32) {
        let mut data=[0;4];let s=ch.encode_utf8(&mut data);
        full(s,s);scalars+=1;
    }
    let alphabet="aAzZ@[\u{60}{ßİıÀàé😀\0";
    for pad in 0..17 {
        for (x,y) in [("Az","aZ"),("[","{"),("@","a"),("É","é"),("ß","s"),("İ","i"),("😀","😀"),("",""),("Q",""),("\0A","\0a")] {
            let left=format!("{}{}{}","r".repeat(pad),x,"V".repeat(17-pad));
            let right=format!("{}{}{}","R".repeat(pad),y,"v".repeat(17-pad));
            full(&left,&right);lanes+=1;
        }
    }
    let s=alphabet.as_bytes();
    for a0 in 0..=s.len()+1 {for a1 in 0..=s.len()+1 {
        for (b0,b1) in [(a0,a1),(0,0),(0,1),(2,3),(s.len(),s.len())] {
            for alias in [false,true] {run(s,s,(a0,a1),(b0,b1),alias);windows+=1;}
        }
    }}
    for invalid in [&[0x80][..],&[0xc0,0x80],&[0xed,0xa0,0x80],&[0xf4,0x90,0x80,0x80]] {
        run(invalid,b"A",(0,1),(0,1),false);run(b"x",invalid,(0,1),(0,1),false);
    }
    println!("pairs {pairs} scalars {scalars} lane_boundaries {lanes} borrowed_windows {windows} invalid_sources 8");
}
