mod borrowed_cases;
mod text_cases;

fn collect<'a>(mut lines: impl DoubleEndedIterator<Item = &'a str> + Clone,
               fork: usize, directions: u64) -> Vec<&'a str> {
    let mut parts = Vec::new();
    for _ in 0..fork {
        let Some(line) = take(&mut lines, directions, parts.len()) else { break };
        parts.push(line);
    }
    let mut other = lines.clone();
    while let Some(line) = take(&mut lines, directions, parts.len()) { parts.push(line); }
    while let Some(line) = take(&mut other, !directions, parts.len()) { parts.push(line); }
    parts
}

fn take<'a>(lines: &mut impl DoubleEndedIterator<Item = &'a str>,
            directions: u64, rank: usize) -> Option<&'a str> {
    if directions >> (rank & 7) & 1 == 0 { lines.next() } else { lines.next_back() }
}

fn history(args: [u64; 4], raw: &[u8]) -> (usize, Option<Vec<u8>>) {
    borrowed_cases::compare(args, raw, |text, _, mode, packed| {
        let kind = (mode >> 2) & 1;
        let fork = (mode >> 3) & 3;
        let directions = (mode >> 5) & 255;
        let rank = (mode >> 13) as usize;
        #[allow(deprecated)]
        let parts = if kind == 0 { collect(text.lines(), fork as usize, directions) }
                    else { collect(text.lines_any(), fork as usize, directions) };
        let part = parts.get(rank).copied();
        let tag = u64::from(part.is_none());
        let item = part.unwrap_or("");
        let mut frame = Vec::new();
        for word in [tag, kind, directions, parts.len() as u64, fork, item.len() as u64, mode, packed] {
            frame.extend_from_slice(&word.to_le_bytes());
        }
        frame.extend_from_slice(item.as_bytes());
        frame
    })
}

fn main() { text_cases::run(history); }
