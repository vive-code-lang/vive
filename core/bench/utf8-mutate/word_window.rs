use std::io::{self,BufRead};

fn part(input:&[u8], first:usize, count:usize)->Option<&[u8]> {
    input.get(first..first.checked_add(count)?)
}

fn evaluate(raw:&[u8], args:[usize;7], find:bool)->Option<u64> {
    let [logical,first,size,child,child_size,index,width]=args;
    let window=part(part(raw,0,logical)?,first,size)?;
    let view=part(window,child,child_size)?;
    if find {
        let wanted=u8::try_from(index).ok()?;
        let found=if width==0 {view.iter().position(|&b|b==wanted)} else {view.iter().rposition(|&b|b==wanted)};
        return found.map(|i|i as u64);
    }
    let bytes=part(view,index,width)?;
    if bytes.len()>8 {return None;}
    let mut word=[0;8];word[..bytes.len()].copy_from_slice(bytes);
    Some(u64::from_be_bytes(word))
}

fn main() {
    let find=std::env::args().nth(1).as_deref()==Some("find");
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();let mut items=line.split_whitespace();
        let args=std::array::from_fn(|_|items.next().unwrap().parse().unwrap());
        let hex=items.next().unwrap();
        let raw=if hex=="-" {vec![]} else {hex.as_bytes().chunks_exact(2)
            .map(|x|u8::from_str_radix(std::str::from_utf8(x).unwrap(),16).unwrap()).collect()};
        let result=evaluate(&raw,args,find);
        println!("{} {}",u8::from(result.is_some()),result.unwrap_or(u64::MAX));
    }
}
