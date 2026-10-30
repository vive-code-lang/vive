mod borrowed_cases;
mod text_cases;

fn observe<'a>(
    mut matches: impl Iterator<Item=(u64, &'a str)>,
    target: u64,
) -> (u64, Option<(u64, &'a str)>) {
    let mut count = 0;
    let mut selected = None;
    for item in matches.by_ref() {
        if count == target { selected = Some(item); }
        count += 1;
    }
    assert!(matches.next().is_none());
    (count, selected)
}

fn history(args: [u64; 4], raw: &[u8]) -> (usize, Option<Vec<u8>>) {
    borrowed_cases::compare(args, raw, |text, pattern, mode, packed| {
        let target = mode >> 4;
        let (count, selected) = match mode & 5 {
            0 => observe(text.matches(pattern).map(|s| (u64::MAX, s)), target),
            1 => observe(text.rmatches(pattern).map(|s| (u64::MAX, s)), target),
            4 => observe(text.match_indices(pattern).map(|(n,s)| (n as u64, s)), target),
            _ => observe(text.rmatch_indices(pattern).map(|(n,s)| (n as u64, s)), target),
        };
        let tag = u64::from(selected.is_none());
        let (index, value) = selected.unwrap_or((u64::MAX, ""));
        let n = value.len() as u64;
        let mut frame = Vec::new();
        for word in [tag,index,n,count,1,n,mode,packed] {
            frame.extend_from_slice(&word.to_le_bytes());
        }
        frame.extend_from_slice(value.as_bytes());
        frame
    })
}

fn main() {
    text_cases::run(history);
}
