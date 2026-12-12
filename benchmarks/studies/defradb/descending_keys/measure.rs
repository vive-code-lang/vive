// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// stock.rs contains the pinned encoder functions and their original constants.
include!("stock.rs");
use std::{hint::black_box, io::{self, Read}, time::Instant};

unsafe extern "C" { fn vive_complement(data: *mut u8, len: usize, out: *mut u64) -> bool; }
fn serial(data: &mut [u8]) {
    let mut n = u64::MAX;
    assert!(unsafe { vive_complement(data.as_mut_ptr(), data.len(), &mut n) });
    assert_eq!(n, data.len() as u64);
}
fn split(data: &mut [u8]) {
    let (left, right) = data.split_at_mut(data.len() / 2);
    std::thread::scope(|scope| {
        let child = scope.spawn(|| serial(right));
        serial(left);
        child.join().unwrap();
    });
}
const PREFIX: [u8; 3] = [165, 0, 7];
fn encode(arm: usize, input: &[u8]) -> Vec<u8> {
    let mut buf = PREFIX.to_vec();
    if arm == 0 { return encode_bytes_descending(buf, input); }
    if arm == 3 {
        buf.push(BYTES_DESC_MARKER);
        for &b in input {
            buf.push(!b);
            if b == ESCAPE { buf.push(!ESCAPED_00); }
        }
        buf.extend_from_slice(&[!ESCAPE, !ESCAPED_TERM]);
    } else {
        buf = encode_bytes_ascending(buf, input);
        buf[PREFIX.len()] = BYTES_DESC_MARKER;
        let tail = &mut buf[PREFIX.len()+1..];
        if arm == 1 { serial(tail); } else { split(tail); }
    }
    buf
}
fn decode_hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap()).collect()
}

type Row = (Vec<u8>, Vec<u8>);
fn encode_batch(data: &[Row], split_work: bool) -> Vec<Vec<u8>> {
    let mut out = vec![Vec::new(); data.len()];
    let fill = |rows: &[Row], results: &mut [Vec<u8>]| {
        for ((raw, _), dst) in rows.iter().zip(results) { *dst = encode(1, raw); }
    };
    if split_work && data.len() >= 2 {
        let cut = data.len()/2;
        let (left, right) = data.split_at(cut);
        let (front, back) = out.split_at_mut(cut);
        std::thread::scope(|s| {
            let child = s.spawn(|| fill(right, back));
            fill(left, front);
            child.join().unwrap();
        });
    } else { fill(data, &mut out); }
    out
}

fn batches(data: &[Row], width: usize) {
    for rows in data.chunks(width).chain([&data[..0], &data[..1]]) {
        for parallel in [false, true] {
            let out = encode_batch(rows, parallel);
            assert_eq!(out.len(), rows.len());
            assert!(out.iter().zip(rows).all(|(d, (_, wanted))| d == wanted));
        }
    }
    let expected: usize = data.iter().map(|(_, d)| d.len() + d[4] as usize).sum();
    let passes = if width == data.len() { 64 } else { 4 };
    for block in 0..4 { for step in 0..2 {
        let arm = (block+step)%2;
        let start = Instant::now();
        let mut sum = 0;
        for _ in 0..passes { for rows in data.chunks(width) {
            let out = black_box(encode_batch(black_box(rows), arm == 1));
            sum += out.iter().map(|d| d.len() + d[4] as usize).sum::<usize>();
        }}
        let elapsed = start.elapsed().as_nanos();
        assert_eq!(sum, expected*passes);
        println!("{block} {arm} {elapsed} {}", data.len()*passes);
    }}
}
fn main() {
    let mut text = String::new(); io::stdin().read_to_string(&mut text).unwrap();
    let data: Vec<_> = text.lines().map(|line| {
        let (raw, expected) = line.split_once(':').unwrap(); (decode_hex(raw), decode_hex(expected))
    }).collect();
    assert!(!data.is_empty());
    if let Some(width) = std::env::args().nth(1) {
        return batches(&data, width.parse().unwrap());
    }
    let controls = [vec![], vec![0], vec![255], vec![0,0,255], (0..=255).collect()];
    // These independent edge rows are not part of the workload distribution.
    for input in controls {
        let stock = encode(0, &input);
        for arm in 1..4 { assert_eq!(encode(arm, &input), stock); }
    }
    for (input, expected) in &data {
        for arm in 0..4 { assert_eq!(&encode(arm, input), expected); }
    }
    let expected_sum: usize = data.iter().map(|(_, d)| d.len() + d[PREFIX.len()+1] as usize).sum();
    for block in 0..4 {
        for step in 0..4 {
            let arm = (step + block) % 4;
            // Identical complete passes in each repetition, amortize the fast clock.
            let repeats = if arm == 2 { 1 } else { 64 };
            let start = Instant::now();
            let mut sum = 0usize;
            for _ in 0..repeats { for (input, _) in &data {
                let d = black_box(encode(arm, black_box(input)));
                sum += d.len() + d[PREFIX.len()+1] as usize;
            }}
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(sum, expected_sum * repeats);
            println!("{block} {arm} {elapsed} {}", data.len()*repeats);
        }
    }
}
