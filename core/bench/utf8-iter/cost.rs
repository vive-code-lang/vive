use std::{slice,str};

#[inline(always)]
fn stream<T>(mut iter: impl DoubleEndedIterator<Item=T>, output:&mut [u8], style:u64,
             item:impl Fn(T)->(u64,u64)) -> Option<u64> {
    let mut count=0;
    let mut remaining=output;
    loop {
        let back=if style<2 { style==1 } else { (count+style)&1 != 0 };
        let next=if back {iter.next_back()} else {iter.next()};
        let Some(entry)=next else {return Some(count)};
        let (index,value)=item(entry);
        let (record,rest)=remaining.split_at_mut_checked(16)?;
        record[..8].copy_from_slice(&index.to_le_bytes());
        record[8..].copy_from_slice(&value.to_le_bytes());
        remaining=rest;
        count+=1;
    }
}

#[no_mangle]
#[inline(never)]
pub fn char_stream(s:&str, output:&mut [u8], style:u64, family:u64)->Option<u64> {
    if family==0 {
        stream(s.char_indices(),output,style,|(i,c)| (i as u64,c as u64))
    } else {
        stream(s.chars(),output,style,|c| (u64::MAX,c as u64))
    }
}

#[no_mangle]
#[inline(never)]
pub fn byte_stream(s:&str, output:&mut [u8], style:u64)->Option<u64> {
    stream(s.bytes(),output,style,|b| (u64::MAX,b.into()))
}

#[no_mangle]
pub unsafe extern "C" fn vive_iterate(p:*const u8,n:usize,dst:*mut u8,cap:usize,
                                      lo:usize,hi:usize,style:u64,family:u64,out:*mut u64)->bool {
    let input=if n==0 {&[]} else {slice::from_raw_parts(p,n)};
    let dest=if cap==0 {&mut []} else {slice::from_raw_parts_mut(dst,cap)};
    let Ok(checked)=str::from_utf8(input) else {return false};
    let owned=checked.to_owned();
    let Some(part)=owned.get(lo..hi) else {return false};
    let count=if family==2 {byte_stream(part,dest,style)} else {char_stream(part,dest,style,family)};
    let Some(count)=count else {return false};
    out.write(count);
    true
}
