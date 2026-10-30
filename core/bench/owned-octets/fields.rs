use std::io::{self, BufRead};

fn field(data: &[u8], start: usize, skip: usize, count: usize, at: usize, layout: usize) -> Option<u64> {
    let (width, big) = match layout {
        0 => (1, false),
        1..=10 => ([2, 3, 4, 6, 8][(layout - 1) / 2], layout % 2 == 0),
        _ => return None,
    };
    let part = data.get(start..)?.get(skip..)?.get(..count)?;
    let field = part.get(at..)?.get(..width)?;
    let mut bytes = [0u8; 8];
    if big {
        bytes[8-width..].copy_from_slice(field);
        Some(u64::from_be_bytes(bytes))
    } else {
        bytes[..width].copy_from_slice(field);
        Some(u64::from_le_bytes(bytes))
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut words = line.split_ascii_whitespace();
        let [start, skip, count, at, layout] = std::array::from_fn(|_| words.next().unwrap().parse().unwrap());
        let hex = words.next().unwrap();
        let raw = if hex == "-" { Vec::new() } else {
            (0..hex.len()).step_by(2)
                .map(|i| u8::from_str_radix(&hex[i..i+2], 16).unwrap()).collect()
        };
        let result = field(&raw, start, skip, count, at, layout);
        println!("{} {}", result.is_some() as u8, result.unwrap_or(0xa501020304050607));
    }
}
