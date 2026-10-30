use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines().map(Result::unwrap) {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let mode: u8 = fields[0].parse().unwrap();
        let lo: usize = fields[1].parse().unwrap();
        let hi: usize = fields[2].parse().unwrap();
        let cap: usize = fields[3].parse().unwrap();
        let denied = fields[4] == "1";
        let raw: Vec<u8> = if fields[5] == "-" { vec![] } else {
            fields[5].as_bytes().chunks_exact(2).map(|p| {
                u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap()
            }).collect()
        };
        let mut out = vec![0xa5; cap + 2];
        let result = if mode == 2 {
            u8::try_from(lo).ok().map(usize::from)
        } else {
            let selected = if mode == 1 { raw.get(lo..hi) } else {
                std::str::from_utf8(&raw).ok().and_then(|text| text.get(lo..hi)).map(str::as_bytes)
            };
            selected.filter(|v| v.len() <= cap && !(denied && !raw.is_empty())).map(|v| {
                out[1..1+v.len()].copy_from_slice(v);
                v.len()
            })
        };
        print!("{} {} ", result.is_some() as u8, result.unwrap_or(usize::MAX));
        for b in out { print!("{b:02x}"); }
        println!();
    }
}
