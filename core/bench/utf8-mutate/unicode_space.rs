mod borrowed_cases;
mod text_cases;

#[allow(deprecated)]
fn trimmed(text: &str, method: u64) -> &str {
    match method {
        1 => text.trim_start(),
        2 => text.trim_end(),
        3 => text.trim(),
        4 => text.trim_left(),
        5 => text.trim_right(),
        _ => unreachable!(),
    }
}

fn take<'a>(iter: &mut std::str::SplitWhitespace<'a>, directions: u64, index: usize) -> Option<&'a str> {
    if directions >> (index & 7) & 1 == 0 { iter.next() } else { iter.next_back() }
}

fn history(args: [u64; 4], raw: &[u8]) -> (usize, Option<Vec<u8>>) {
    borrowed_cases::compare(args, raw, |text, _, mode, packed| {
        let method=(mode >> 2) & 7;
        let directions=(mode >> 5) & 255;
        let fork=(mode >> 13) & 3;
        let rank=(mode >> 15) as usize;
        let mut parts=Vec::new();
        if method == 0 {
            let mut words=text.split_whitespace();
            for _ in 0..fork {
                let Some(part)=take(&mut words,directions,parts.len()) else {break};
                parts.push(part);
            }
            let mut copy=words.clone();
            while let Some(part)=take(&mut words,directions,parts.len()) {parts.push(part);}
            while let Some(part)=take(&mut copy,!directions,parts.len()) {parts.push(part);}
        } else {
            parts.push(trimmed(text,method));
        }
        let selected=parts.get(rank).copied();
        let tag=u64::from(selected.is_none());
        let item=selected.unwrap_or("");
        let mut frame=Vec::new();
        for word in [tag,method,directions,parts.len() as u64,fork,item.len() as u64,mode,packed] {
            frame.extend_from_slice(&word.to_le_bytes());
        }
        frame.extend_from_slice(item.as_bytes());
        frame
    })
}

fn domain() {
    use std::io::Write;
    let classes: Vec<_>=(0..=0x110000)
        .map(|code| char::from_u32(code).map_or(0,|c| 1+u8::from(c.is_whitespace())))
        .collect();
    std::io::stdout().write_all(&classes).unwrap();
}

fn encoded() {
    use std::io::Write;
    let mut tape=Vec::new();
    for code in 0..=0x110000 {
        if let Some(c)=char::from_u32(code) {
            let mut buffer=[0;4];
            let bytes=c.encode_utf8(&mut buffer).as_bytes();
            tape.push(bytes.len() as u8);
            tape.extend_from_slice(bytes);
        } else {
            tape.push(0);
        }
    }
    std::io::stdout().write_all(&tape).unwrap();
}

fn spans() {
    use std::io::{self,BufRead};
    for row in io::stdin().lock().lines() {
        let row=row.unwrap();
        let mut fields=row.split_whitespace();
        let method=fields.next().unwrap().parse::<u64>().unwrap();
        let lo=fields.next().unwrap().parse::<usize>().unwrap();
        let hi=fields.next().unwrap().parse::<usize>().unwrap();
        let hex=fields.next().unwrap();
        let raw:Vec<u8>=if hex=="-" {vec![]} else {
            (0..hex.len()).step_by(2).map(|i|u8::from_str_radix(&hex[i..i+2],16).unwrap()).collect()
        };
        let Ok(text)=std::str::from_utf8(&raw) else {println!("-");continue};
        let Some(view)=text.get(lo..hi) else {println!("-");continue};
        let part=trimmed(view,method);
        println!("{} {}",part.as_ptr() as usize-text.as_ptr() as usize,part.len());
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("domain")=>domain(),
        Some("encoded")=>encoded(),
        Some("spans")=>spans(),
        None=>text_cases::run(history),
        _=>unreachable!(),
    }
}
