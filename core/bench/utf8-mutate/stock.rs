use std::io::{self, BufRead, BufWriter, Write};
use std::{env, fs::File};

struct Alloc { attempts:usize, denied:usize }
impl Alloc {
    fn take(&mut self) -> bool {
        let i=self.attempts; self.attempts+=1; i!=self.denied
    }
}

fn reserve(text:&mut String, add:usize, exact:bool, alloc:&mut Alloc)->bool {
    let Some(needed)=text.len().checked_add(add) else {return false};
    if needed>isize::MAX as usize {return false;}
    if needed<=text.capacity() {return true;}
    let cap=if exact {needed} else {needed.max(text.capacity()*2).max(8)};
    if cap>isize::MAX as usize {return false;}
    // Vive packs eight logical bytes per allocator word. Force a physical
    // refusal only when the request would acquire more words.
    if cap.div_ceil(8)>text.capacity().div_ceil(8) && !alloc.take() {return false;}
    let result=if exact {text.try_reserve_exact(add)} else {text.try_reserve(add)};
    result.unwrap();
    assert_eq!(text.capacity(),cap);
    true
}
fn scalar(x:u64)->Option<char> {
    u32::try_from(x).ok().and_then(char::from_u32)
}
fn emit_scalars(file:&str) {
    let mut out=BufWriter::new(File::create(file).unwrap());
    for word in (0..=0x110000).chain([u32::MAX as u64,u64::MAX]) {
        let mut slot=[0xa5;4];
        let width=match scalar(word) {
            Some(ch)=>{
                let mut text=String::new();
                text.push(ch);
                slot[..text.len()].copy_from_slice(text.as_bytes()); text.len()
            }
            None=>0,
        };
        out.write_all(&[width as u8]).unwrap(); out.write_all(&slot).unwrap();
    }
}
fn emit(text:String,tag:u64,returned:usize,attempts:usize)->(usize,Option<Vec<u8>>) {
    let mut frame=Vec::new();
    for field in [tag,text.len() as u64,text.capacity() as u64,returned as u64] {
        frame.extend_from_slice(&field.to_le_bytes());
    }
    frame.extend_from_slice(text.as_bytes());
    (attempts,Some(frame))
}

fn indexed(raw:&[u8],args:[u64;7])->(usize,Option<Vec<u8>>) {
    use std::panic::{catch_unwind, AssertUnwindSafe};
    let [reserve_by,keep,op,word,lo,hi,denied]=args.map(|x|x as usize);
    let mut alloc=Alloc{attempts:0,denied};
    let Ok(initial)=std::str::from_utf8(raw) else {return(0,None);};
    if !raw.is_empty() && !alloc.take() {return(alloc.attempts,None);}
    let mut text=String::with_capacity(raw.len());text.push_str(initial);
    if !reserve(&mut text,reserve_by,true,&mut alloc) {return(alloc.attempts,None);}
    if catch_unwind(AssertUnwindSafe(||text.truncate(keep))).is_err() {return(alloc.attempts,None);}
    let mut returned=0;
    let tag=match op {
        5=>match scalar(word as u64) {
            None=>2,
            Some(ch)=>{
                returned=ch as usize;
                if !text.is_char_boundary(lo) {
                    assert!(catch_unwind(AssertUnwindSafe(||text.insert(lo,ch))).is_err());3
                } else if reserve(&mut text,ch.len_utf8(),false,&mut alloc) {text.insert(lo,ch);0} else {3}
            },
        },
        6=>match catch_unwind(AssertUnwindSafe(||text.remove(lo))) {
            Ok(ch)=>{returned=ch as usize;0},Err(_)=>6,
        },
        7=>if catch_unwind(AssertUnwindSafe(||text.replace_range(lo..hi,""))).is_ok(){0}else{6},
        _=>unreachable!(),
    };
    emit(text,tag,returned,alloc.attempts)
}

fn one(raw:&[u8],args:[u64;7])->(usize,Option<Vec<u8>>) {
    if args[2]>=5 {return indexed(raw,args);}
    let [cap,fill,op,arg,lo,hi,denied]=args.map(|x|x as usize);
    let mut alloc=Alloc {attempts:0,denied};
    if cap>isize::MAX as usize || (cap>0 && !alloc.take()) {return (alloc.attempts,None);}
    let mut text=String::with_capacity(cap);
    let mut tag=0u64;
    let mut returned=0;
    for i in 0..fill {
        if !reserve(&mut text,1,false,&mut alloc) {tag=1;break;}
        text.push(char::from(b'A'+(i%16) as u8));
    }
    if tag==0 {
        match op {
            0=>match scalar(arg as u64) {
                None=>tag=2,
                Some(ch)=>{
                    if reserve(&mut text,ch.len_utf8(),false,&mut alloc) {text.push(ch);}
                    else {tag=3;}
                }
            },
            1|2=>{if !reserve(&mut text,arg,op==2,&mut alloc) {tag=4;}},
            3|4=>{
                if op==4 {text.truncate(arg);}
                let valid=std::str::from_utf8(raw).is_ok();
                if !valid || (!raw.is_empty() && !alloc.take()) {tag=5;}
                else {
                    let source=String::from_utf8(raw.to_vec()).unwrap();
                    if let Some(part)=source.get(lo..hi) {
                        returned=part.len();
                        if reserve(&mut text,returned,false,&mut alloc) {text.push_str(part);}
                        else {tag=7;}
                        assert_eq!(part.len(),returned);
                    } else {tag=6;}
                }
            }
            _=>unreachable!(),
        }
    }
    emit(text,tag,returned,alloc.attempts)
}

fn main() {
    std::panic::set_hook(Box::new(|_|{}));
    let argv:Vec<_>=env::args().collect();
    if argv.len()==2 {emit_scalars(&argv[1]);return;}
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let fields:Vec<_>=line.split_whitespace().collect();
        let numbers:Vec<u64>=fields[..7].iter().map(|s|s.parse().unwrap()).collect();
        let hex=fields[7];
        let bytes=if hex=="-" {vec![]} else {
            hex.as_bytes().chunks_exact(2).map(|p|u8::from_str_radix(std::str::from_utf8(p).unwrap(),16).unwrap()).collect()
        };
        let (attempts,frame)=one(&bytes,numbers.try_into().unwrap());
        match frame {
            None=>println!("0 {attempts}"),
            Some(data)=>{print!("1 {attempts} ");for b in data {print!("{b:02x}");}println!();}
        }
    }
}
