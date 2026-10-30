mod borrowed_cases;
mod text_cases;

fn observe<'a>(mut parts: impl Iterator<Item=&'a str>, rank: u64) -> (u64,Option<&'a str>) {
    let mut n = 0;
    let mut selected = None;
    for part in parts.by_ref() {
        if n == rank { selected = Some(part); }
        n += 1;
    }
    assert!(parts.next().is_none());
    (n,selected)
}

fn history(args: [u64;4], raw: &[u8]) -> (usize,Option<Vec<u8>>) {
    borrowed_cases::compare(args,raw,|text,needle,mode,packed| {
        let method = (mode >> 2) & 7;
        let field = (mode >> 5) & 255;
        let limit = if field == 255 { usize::MAX } else { field as usize };
        let rank = (mode & (u64::MAX >> 1)) >> 13;
        let (n,part) = match method {
            0 => observe(text.split(needle),rank),
            1 => observe(text.rsplit(needle),rank),
            2 => observe(text.splitn(limit,needle),rank),
            3 => observe(text.rsplitn(limit,needle),rank),
            4 => observe(text.split_terminator(needle),rank),
            5 => observe(text.rsplit_terminator(needle),rank),
            6 => observe(text.split_inclusive(needle),rank),
            _ => unreachable!(),
        };
        let tag = u64::from(part.is_none());
        let item = part.unwrap_or("");
        let mut frame = Vec::new();
        for word in [tag,method,limit as u64,n,1,item.len() as u64,mode,packed] {
            frame.extend_from_slice(&word.to_le_bytes());
        }
        frame.extend_from_slice(item.as_bytes());
        frame
    })
}

fn main() {
    text_cases::run(history);
}
