mod borrowed_cases;
mod text_cases;

fn history(args: [u64; 4], raw: &[u8]) -> (usize, Option<Vec<u8>>) {
    borrowed_cases::compare(args, raw, |text, _, mode, packed| {
        let method = (mode >> 2) & 7;
        let directions = (mode >> 5) & 255;
        let rank = mode >> 13;
        let (mut count, mut part) = (0, None);
        if method == 0 {
            let mut words = text.split_ascii_whitespace();
            loop {
                let back = directions >> (count & 7) & 1 != 0;
                let next = if back { words.next_back() } else { words.next() };
                let Some(word) = next else { break };
                if count == rank { part = Some(word) }
                count += 1;
            }
            assert!(words.next().is_none() && words.next_back().is_none());
        } else {
            let trimmed = match method {
                1 => text.trim_ascii_start(),
                2 => text.trim_ascii_end(),
                3 => text.trim_ascii(),
                _ => unreachable!(),
            };
            count = 1;
            if rank == 0 { part = Some(trimmed) }
        }
        let tag = u64::from(part.is_none());
        let item = part.unwrap_or("");
        let mut frame = Vec::new();
        for word in [tag, method, directions, count, 1, item.len() as u64, mode, packed] {
            frame.extend_from_slice(&word.to_le_bytes());
        }
        frame.extend_from_slice(item.as_bytes());
        frame
    })
}

fn main() { text_cases::run(history); }
