use std::{env,hint::black_box};

type Native = unsafe extern "C" fn(*const u8,usize,*const u8,usize,*mut u8,usize,u64,u64,u64,u64,u64,*mut u64)->bool;
unsafe extern "C" {
    fn text_meter(on:u64,sample:u64)->bool;
    fn vive_search(raw:*const u8,n:usize,other:*const u8,m:usize,out:*mut u8,room:usize,
                   a:u64,b:u64,c:u64,d:u64,op:u64,sample:*mut u64)->bool;
    fn cpp_search(raw:*const u8,n:usize,other:*const u8,m:usize,out:*mut u8,room:usize,
                  a:u64,b:u64,c:u64,d:u64,op:u64,sample:*mut u64)->bool;
}

fn visit<'a>(matches: impl Iterator<Item=(usize,&'a str)>, mut out: Option<&mut [u8]>) -> u64 {
    let mut sample: u64 = 0;
    for (ordinal,(index,item)) in matches.enumerate() {
        let index = index as u64;
        let n = item.len() as u64;
        sample = sample.wrapping_mul(257).wrapping_add(index)
                       .wrapping_mul(257).wrapping_add(n).wrapping_add(1);
        if let Some(frame) = out.as_deref_mut() {
            let pos = ordinal * 16;
            frame[pos..pos+8].copy_from_slice(&index.to_le_bytes());
            frame[pos+8..pos+16].copy_from_slice(&n.to_le_bytes());
        }
    }
    sample
}

fn match_visit(text: &str, needle: &str, op: usize, out: Option<&mut [u8]>) -> u64 {
    if op == 5 { visit(text.match_indices(needle),out) }
    else { visit(text.rmatch_indices(needle),out) }
}

fn segment_visit<'a>(parts: impl Iterator<Item=&'a str>, mut out: Option<&mut [u8]>) -> u64 {
    let mut sample: u64 = 0;
    let mut pos = 0;
    for part in parts {
        let n = part.len();
        sample = sample.wrapping_mul(257).wrapping_add(n as u64).wrapping_add(1);
        if let Some(frame) = out.as_deref_mut() {
            frame[pos..pos+8].copy_from_slice(&(n as u64).to_le_bytes());
            pos += 8;
            frame[pos..pos+n].copy_from_slice(part.as_bytes());
            pos += n;
        }
    }
    sample
}

fn split_visit(text: &str, needle: &str, op: usize, out: Option<&mut [u8]>) -> u64 {
    let encoded = op - 7;
    let limit = match encoded >> 3 { 255 => usize::MAX, n => n };
    match encoded & 7 {
        0 => segment_visit(text.split(needle),out),
        1 => segment_visit(text.rsplit(needle),out),
        2 => segment_visit(text.splitn(limit,needle),out),
        3 => segment_visit(text.rsplitn(limit,needle),out),
        4 => segment_visit(text.split_terminator(needle),out),
        5 => segment_visit(text.rsplit_terminator(needle),out),
        6 => segment_visit(text.split_inclusive(needle),out),
        _ => unreachable!(),
    }
}

fn stock(raw:&[u8],pat:&[u8],bounds:[usize;4],op:usize,out:&mut[u8],marked:bool)->u64 {
    let [a,b,c,d]=bounds;
    let text=String::from_utf8(raw.to_vec()).unwrap();
    let needle=String::from_utf8(pat.to_vec()).unwrap();
    let text=black_box(&text[a..b]);
    let needle=black_box(&needle[c..d]);
    if marked {unsafe{text_meter(1,0);}}
    if op >= 7 {
        let sample = split_visit(text,needle,op,None);
        if marked {unsafe{text_meter(0,sample);}}
        assert_eq!(split_visit(text,needle,op,Some(out)),sample);
        return sample;
    }
    if op >= 5 {
        let sample = match_visit(text,needle,op,None);
        if marked {unsafe{text_meter(0,sample);}}
        assert_eq!(match_visit(text,needle,op,Some(out)),sample);
        return sample;
    }
    let mut parts=None;
    let sample=match op {
        0=>text.find(needle).map_or(0,|i|i+1),
        1=>text.rfind(needle).map_or(0,|i|i+1),
        2=>usize::from(text.contains(needle)),
        3|4=>{
            parts=if op==3{text.split_once(needle)}else{text.rsplit_once(needle)};
            parts.map_or(0,|(left,_)|left.len()+1)
        }
        _=>unreachable!(),
    } as u64;
    if marked {unsafe{text_meter(0,sample);}}
    if let Some((left,right))=parts {
        out[64..64+left.len()].copy_from_slice(left.as_bytes());
        out[64+left.len()..64+left.len()+right.len()].copy_from_slice(right.as_bytes());
    }
    sample
}

fn data(kind:&str,n:usize,m:usize)->(Vec<u8>,Vec<u8>) {
    let mut text=vec![b'a';n];
    let mut needle=vec![b'a';m];
    match kind {
        "empty"=>{}
        "unicode-empty"=>{
            let unit="aé中🙂".as_bytes();
            assert_eq!(n%unit.len(),0);
            text=unit.repeat(n/unit.len());
        }
        "early"|"late"|"absent"=>{
            for (i,c) in text.iter_mut().enumerate(){*c=b'A'+((i*31+7)%23) as u8;}
            for (i,c) in needle.iter_mut().enumerate(){*c=b'0'+(i%10) as u8;}
            match kind {
                "early"=>text[..m].copy_from_slice(&needle),
                "late"=>text[n-m..].copy_from_slice(&needle),
                _=>{}
            }
        }
        "periodic-miss"=>needle[m-1]=b'b',
        "periodic-interior-miss"=>needle[m/2]=b'b',
        "periodic-both-present"=>{
            for (i,c) in text.iter_mut().enumerate(){*c=b'a'+(i%2) as u8;}
            for (i,c) in needle.iter_mut().enumerate(){*c=b'a'+(i%2) as u8;}
            needle[m/2]=needle[m/2-1];
        }
        "periodic-hit"=>{},
        "overlap"=>{
            for (i,c) in text.iter_mut().enumerate(){*c=b'a'+(i%2) as u8;}
            for (i,c) in needle.iter_mut().enumerate(){*c=b'a'+(i%2) as u8;}
        }
        "unicode-late"=>{
            needle="é中🙂".as_bytes().to_vec();
            text[n-needle.len()..].copy_from_slice(&needle);
        }
        "unicode-two"=>{
            needle="é".as_bytes().to_vec();
            text[n-needle.len()..].copy_from_slice(&needle);
        }
        _=>unreachable!(),
    }
    (text,needle)
}


#[no_mangle]
pub extern "C" fn search_clock_run(role:u32, case:usize, reps:usize)->u64 {
    let cases = [("late",65536,2,3,1,0),
("absent",65536,2,7,4,1),
("periodic-hit",8192,1,3,1,7),
("overlap",8192,3,3,1,7)];
    let (kind,n,m,h,p,op)=cases[case];
    let (body,word)=data(kind,n,m);
    let mut raw=vec![b'#';h]; raw.extend_from_slice(&body);
    let mut pat=vec![b'_';p]; pat.extend_from_slice(&word); pat.push(b'!');
    let bounds=[h,h+n,p,p+word.len()];
    let room=if op>=5 {16*(n+1)+16} else {raw.len()+65};
    let mut gold=vec![0xa5;room];
    let expected=stock(&raw,&pat,bounds,op,&mut gold,false);
    let digest=gold.iter().fold(expected,|v,&b|v.wrapping_mul(257).wrapping_add(b as u64));
    let mut out=vec![0xa5;room];
    let mut sum:u64=0;
    for _ in 0..reps {
        out.fill(0xa5);
        let value=if role==2 {stock(&raw,&pat,bounds,op,&mut out,true)} else {
            let provider:Native=if role==3{cpp_search}else{vive_search};
            let [a,b,c,d]=bounds;
            let mut result=u64::MAX;
            assert!(unsafe{provider(raw.as_ptr(),raw.len(),pat.as_ptr(),pat.len(),out.as_mut_ptr(),
                out.len(),a as u64,b as u64,c as u64,d as u64,op as u64,&mut result)});
            result
        };
        assert_eq!(value,expected);
        assert_eq!(out,gold);
        sum=sum.wrapping_add(black_box(digest));
    }
    sum
}
