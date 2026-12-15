// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// stock.rs contains the pinned encoder functions and their original constants.
include!("stock.rs");
use std::{io::{self, Read}, time::Instant};
#[cfg(not(postings))]
use std::hint::black_box;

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

#[cfg(not(postings))]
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
#[cfg(postings)]
fn build_index(data: &[Row], path: &str) {
    use std::ffi::{c_char, c_void, CString};
    type Statement = *mut c_void;
    unsafe extern "C" {
        fn prepare_index(path: *const c_char) -> Statement;
        fn begin_index(stmt: Statement);
        fn insert_posting(stmt: Statement, key: *const u8, len: usize, id: i64);
        fn commit_index(stmt: Statement);
        fn reopen_index(stmt: Statement, path: *const c_char) -> Statement;
        fn expect_posting(stmt: Statement, key: *const u8, len: usize, id: i64);
        fn finish_index(stmt: Statement);
    }
    // IDs identify input positions within a shuffle. Sort by the original
    // strings descending, not by the encoder or the expected wire bytes.
    let mut order: Vec<_> = (0..data.len()).collect();
    order.sort_by(|&a, &b| data[b].0.cmp(&data[a].0).then(a.cmp(&b)));
    let filename = CString::new(path).unwrap();
    for block in 0..4 {
        for step in 0..2 {
            let arm = (block + step) % 2;
            std::fs::File::create_new(path).unwrap();
            // One statement owner, used only on this thread. Each insert
            // clears its borrowed key binding before returning.
            let stmt = unsafe { prepare_index(filename.as_ptr()) };
            let start = Instant::now();
            unsafe { begin_index(stmt) };
            let keys = encode_batch(data, arm == 1);
            for (id, key) in keys.iter().enumerate() {
                unsafe { insert_posting(stmt, key.as_ptr(), key.len(), id as i64) };
            }
            drop(keys);
            unsafe { commit_index(stmt) };
            let elapsed = start.elapsed().as_nanos();
            let reader = unsafe { reopen_index(stmt, filename.as_ptr()) };
            for &id in &order {
                let key = &data[id].1;
                unsafe { expect_posting(reader, key.as_ptr(), key.len(), id as i64) };
            }
            unsafe { finish_index(reader) };
            std::fs::remove_file(path).unwrap();
            println!("{block} {arm} {elapsed} {}", data.len());
        }
    }
}

fn main() {
    #[cfg(postings)]
    if std::env::args().nth(1).as_deref() == Some("--sqlite-version") {
        unsafe extern "C" { fn sqlite3_libversion_number() -> i32; }
        println!("{}", unsafe { sqlite3_libversion_number() });
        return;
    }
    let mut text = String::new(); io::stdin().read_to_string(&mut text).unwrap();
    let data: Vec<_> = text.lines().map(|line| {
        let (raw, expected) = line.split_once(':').unwrap(); (decode_hex(raw), decode_hex(expected))
    }).collect();
    assert!(!data.is_empty());
    #[cfg(postings)]
    return build_index(&data, &std::env::args().nth(1).unwrap());
    #[cfg(not(postings))]
    measure(&data);
}

#[cfg(not(postings))]
fn measure(data: &[Row]) {
    if let Some(width) = std::env::args().nth(1) {
        return batches(data, width.parse().unwrap());
    }
    let controls = [vec![], vec![0], vec![255], vec![0,0,255], (0..=255).collect()];
    // These independent edge rows are not part of the workload distribution.
    for input in controls {
        let stock = encode(0, &input);
        for arm in 1..4 { assert_eq!(encode(arm, &input), stock); }
    }
    for (input, expected) in data {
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
            for _ in 0..repeats { for (input, _) in data {
                let d = black_box(encode(arm, black_box(input)));
                sum += d.len() + d[PREFIX.len()+1] as usize;
            }}
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(sum, expected_sum * repeats);
            println!("{block} {arm} {elapsed} {}", data.len()*repeats);
        }
    }
}
