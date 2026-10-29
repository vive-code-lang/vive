use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let p: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [mode, shape, n, start, count, gap, limit] = p[..] else { panic!() };
        let rows: Vec<Vec<u64>> = (0..n).map(|i| {
            (0..(shape >> (2*i) & 3)).map(|j| ((i+1)*256+j+1) as u64).collect()
        }).collect();
        let separator: Vec<u64> = (0..gap+2).map(|j| (16384+j+1) as u64).collect();
        let Some(slice) = start.checked_add(count).and_then(|end| rows.get(start..end)) else {
            println!("0"); continue;
        };
        let result = if mode == 0 {
            let mut result = slice.concat();
            result.truncate(limit);
            result
        } else {
            slice.join(&separator[1..1+gap])
        };
        print!("1 {}",result.len());
        for value in result { print!(" {value}"); }
        println!();
    }
}
