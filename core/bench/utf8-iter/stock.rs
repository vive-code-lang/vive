use std::{env, fs, io::{BufWriter, Write}};

fn consume<T>(mut iter: impl DoubleEndedIterator<Item=T>, style:u8, item:impl Fn(T)->(u64,u64))
    -> Vec<(u64,u64)> {
    let mut out = Vec::new();
    loop {
        let back = if style < 2 { style == 1 } else { (out.len() + style as usize) & 1 != 0 };
        let next = if back { iter.next_back() } else { iter.next() };
        match next {
            Some(value) => out.push(item(value)),
            None => return out,
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let input = fs::read(&args[1]).unwrap();
    let mut output = BufWriter::new(fs::File::create(&args[2]).unwrap());
    let (mut cases,mut valid,mut accepted,mut yielded) = (0,0,0,0);
    let mut raw = input.as_slice();
    while !raw.is_empty() {
        let n = usize::from(raw[0]);
        let [lo,hi,style,family] = raw[1..5].try_into().unwrap();
        let data = &raw[5..5+n];
        raw = &raw[5+n..];
        cases += 1;
        let Ok(text) = str::from_utf8(data) else {
            output.write_all(&[0,0]).unwrap();continue
        };
        valid += 1;
        let Some(part) = text.get(usize::from(lo)..usize::from(hi)) else {
            output.write_all(&[1,0]).unwrap();continue
        };
        let entries = match family {
            0 => consume(part.char_indices(),style,|(i,c)| (i as u64,c as u64)),
            1 => consume(part.chars(),style,|c| (u64::MAX,c as u64)),
            2 => consume(part.bytes(),style,|b| (u64::MAX,b.into())),
            _ => unreachable!(),
        };
        accepted += 1;
        yielded += entries.len();
        output.write_all(&[2,entries.len() as u8]).unwrap();
        for (index,value) in entries {
            output.write_all(&index.to_le_bytes()).unwrap();
            output.write_all(&value.to_le_bytes()).unwrap();
        }
    }
    println!("{cases} queries, {valid} valid strings, {accepted} accepted ranges, {yielded} exact records");
}
