use std::io::{self,BufRead};

fn seek(data: &[u8], start: usize, skip: usize, count: usize, target: u64, reverse: bool) -> Option<usize> {
    let byte = u8::try_from(target).ok()?;
    let part = data.get(start..)?.get(skip..)?.get(..count)?;
    if reverse { part.iter().rposition(|&x| x == byte) }
    else { part.iter().position(|&x| x == byte) }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut args = line.split_ascii_whitespace();
        let start = args.next().unwrap().parse().unwrap();
        let skip = args.next().unwrap().parse().unwrap();
        let count = args.next().unwrap().parse().unwrap();
        let target = args.next().unwrap().parse().unwrap();
        let reverse = args.next().unwrap() != "0";
        let hex = args.next().unwrap();
        let data = if hex=="-" { Vec::new() } else { (0..hex.len()).step_by(2)
            .map(|i|u8::from_str_radix(&hex[i..i+2],16).unwrap()).collect() };
        let result=seek(&data,start,skip,count,target,reverse);
        println!("{} {}",result.is_some() as u8,result.map(|i|i as u64).unwrap_or(0xa501020304050607));
    }
}
