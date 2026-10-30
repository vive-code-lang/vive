use std::{env,hint::black_box};

unsafe extern "C" {
    fn text_meter(on:u64,sample:u64)->bool;
    #[cfg_attr(text_cpp, link_name="cpp_edges")]
    fn vive_edges(h:*const u8,n:usize,p:*const u8,m:usize,out:*mut u8,room:usize,
                  first:u64,stop:u64,from:u64,last:u64,op:u64,sample:*mut u64)->bool;
}

fn stock(raw:&[u8],pattern:&[u8],bounds:[usize;4],op:usize,out:&mut[u8],marked:bool)->u64 {
    let [first,stop,from,last]=bounds;
    let mut text=String::from_utf8(raw.to_vec()).unwrap();
    if op==4 {
        let text=black_box(&mut text);
        if marked {unsafe {text_meter(1,0);}}
        let tail=text.split_off(first);
        let sample=(((text.len()*257+text.capacity())*257+tail.len())*257+tail.capacity()) as u64;
        if marked {unsafe {text_meter(0,sample);}}
        out[..text.len()].copy_from_slice(text.as_bytes());
        out[text.len()..text.len()+tail.len()].copy_from_slice(tail.as_bytes());
        return sample;
    }
    let pattern=String::from_utf8(pattern.to_vec()).unwrap();
    let text=black_box(&text[first..stop]);
    let needle=black_box(&pattern[from..last]);
    if marked {unsafe {text_meter(1,0);}}
    let mut rest=None;
    let sample=match op {
        0=>u64::from(text.starts_with(needle)),
        1=>u64::from(text.ends_with(needle)),
        2|3=>{
            rest=if op==2 {text.strip_prefix(needle)} else {text.strip_suffix(needle)};
            rest.map_or(0,|x|x.len() as u64+1)
        }
        _=>unreachable!(),
    };
    if marked {unsafe {text_meter(0,sample);}}
    if let Some(rest)=rest {out[64..64+rest.len()].copy_from_slice(rest.as_bytes());}
    sample
}

fn main() {
    let argv:Vec<String>=env::args().collect();
    let vals:Vec<usize>=argv[2..].iter().map(|x|x.parse().unwrap()).collect();
    let [n,m,h,p,op,mismatch,cut]=vals[..] else {panic!()};
    let body:Vec<u8>=(0..n).map(|i|b'A'+(i%23) as u8).collect();
    let mut raw=vec![b'#';h];raw.extend_from_slice(&body);
    let mut word=if m>n {vec![b'?';m]} else if op%2==1 {body[n-m..].to_vec()} else {body[..m].to_vec()};
    if mismatch!=0 && m!=0 {word[if mismatch==1 {0} else {m-1}]=b'~';}
    let mut pattern=vec![b'_';p];pattern.extend_from_slice(&word);pattern.push(b'!');
    let bounds=[if op==4 {cut} else {h},h+n,p,p+m];
    let mut out=vec![0xa5;raw.len()+65];
    let sample=if argv[1]=="rust" {
        stock(&raw,&pattern,bounds,op,&mut out,true)
    } else {
        let [first,stop,from,last]=bounds.map(|x|x as u64);
        let mut s=0;
        assert!(unsafe {vive_edges(raw.as_ptr(),raw.len(),pattern.as_ptr(),pattern.len(),out.as_mut_ptr(),
                                 out.len(),first,stop,from,last,op as u64,&mut s)});
        s
    };
    let mut golden=vec![0xa5;out.len()];
    assert_eq!(sample,stock(&raw,&pattern,bounds,op,&mut golden,false));
    assert_eq!(out,golden);
    println!("{sample} {}",out.iter().fold(sample,|h,&b|h.wrapping_mul(257).wrapping_add(b as u64)));
}
