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

fn main() { text_cases::run(history); }
