use std::io::{self,BufRead};

fn split(input:&[u8],extra:usize,cut:usize,denied:usize)->(usize,Option<Vec<u8>>) {
    let Ok(source)=std::str::from_utf8(input) else {return (0,None)};
    let mut attempts=0;
    let mut allocate=|| {let i=attempts;attempts+=1;i!=denied};
    if !source.is_empty() && !allocate() {return (attempts,None);}
    let mut left=source.to_owned();
    let Some(capacity)=left.len().checked_add(extra) else {return (attempts,None)};
    if capacity>isize::MAX as usize {return (attempts,None);}
    if capacity.div_ceil(8)>left.capacity().div_ceil(8) && !allocate() {return (attempts,None);}
    left.try_reserve_exact(extra).unwrap();
    let backing=left.as_ptr();
    let (tag,right)=if !left.is_char_boundary(cut) || (cut<left.len() && !allocate()) {
        (1,String::new())
    } else {
        (0,left.split_off(cut))
    };
    assert_eq!(left.as_ptr(),backing);
    let mut frame=Vec::new();
    for field in [tag,left.len(),right.len(),right.capacity(),cut,left.len()+right.len(),left.capacity(),extra] {
        frame.extend_from_slice(&(field as u64).to_le_bytes());
    }
    frame.extend_from_slice(left.as_bytes());
    frame.extend_from_slice(right.as_bytes());
    (attempts,Some(frame))
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let fields:Vec<_>=line.split_whitespace().collect();
        let hex=fields[4];
        let raw=if hex=="-" {vec![]} else {
            hex.as_bytes().chunks_exact(2)
                .map(|p|u8::from_str_radix(std::str::from_utf8(p).unwrap(),16).unwrap()).collect()
        };
        let (tries,frame)=split(&raw,fields[0].parse().unwrap(),fields[2].parse().unwrap(),fields[3].parse().unwrap());
        match frame {
            None=>println!("0 {tries}"),
            Some(data)=>{print!("1 {tries} ");for b in data {print!("{b:02x}");}println!();}
        }
    }
}
