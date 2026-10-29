use std::{env,fs,io::{BufWriter,Write}};

fn add(h:&mut u64,value:u64) { *h=h.wrapping_mul(33).wrapping_add(value); }
fn fold(h:&mut u64,view:&str,index:usize) {
    add(h,view.len() as u64); add(h,view.is_empty() as u64);
    add(h,view.is_char_boundary(index) as u64);
    add(h,view.as_bytes().get(index).map_or(256,|b|u64::from(*b)));
    for byte in view.bytes(){add(h,byte.into());}
}
fn split_fold(h:&mut u64,view:&str,mid:usize,index:usize) {
    let split=view.split_at_checked(mid);
    add(h,split.is_some() as u64);
    if let Some((left,right))=split {fold(h,left,index);fold(h,right,index);}
}
fn main() {
    let args:Vec<_>=env::args().collect();
    let input=fs::read(&args[1]).unwrap();
    let mut output=BufWriter::new(fs::File::create(&args[2]).unwrap());let mut bytes=&input[..];
    let (mut total,mut slices,mut splits)=(0,0,0);
    while !bytes.is_empty() {
        let n=usize::from(bytes[0]);let data=&bytes[1..1+n];bytes=&bytes[1+n..];
        let mut vals=[0_usize;4];
        for v in &mut vals{*v=u64::from_le_bytes(bytes[..8].try_into().unwrap()) as usize;bytes=&bytes[8..];}
        let [lo,hi,mid,index]=vals;let Ok(full)=str::from_utf8(data) else {
            output.write_all(&[0;9]).unwrap();total+=1;continue
        };
        let mut h=17;
        let part=full.get(lo..hi);
        add(&mut h,part.is_some() as u64);
        if let Some(s)=part {slices+=1;fold(&mut h,s,index);split_fold(&mut h,s,mid,index);}
        splits+=full.split_at_checked(mid).is_some() as usize;
        split_fold(&mut h,full,mid,index);fold(&mut h,full,index);
        output.write_all(&[1]).unwrap();output.write_all(&h.to_le_bytes()).unwrap();total+=1;
    }
    println!("{total} original queries, {slices} valid subranges, {splits} valid full splits");
}
