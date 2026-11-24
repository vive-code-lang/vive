// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod generated;

use generated::for_each_parallel;
use std::io::{self, Read};

extern "C" {
    fn permit_workers(budget: u32);
    fn attempts() -> u32;
    fn successes() -> u32;
    fn vive_traversal_visit(
        cell: *mut u8,
        len: usize,
        logical: u64,
        tag: *mut u64,
        word: *mut u64,
    ) -> bool;
}

#[derive(Default)]
struct Cell {
    byte: u8,
    visits: usize,
    index: usize,
    returned: bool,
    tag: u64,
    word: u64,
}

fn main() {
    let budget = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut backing: Vec<Cell> = input
        .split_whitespace()
        .map(|byte| Cell {
            byte: byte.parse().unwrap(),
            ..Cell::default()
        })
        .collect();
    let end = backing.len() - 2;
    // The test is the only user of the launch actor. Its counters are read after all joins.
    unsafe { permit_workers(budget) };
    for_each_parallel(&mut backing[2..end], |index, cell| {
        let mut tag = u64::MAX;
        let mut word = u64::MAX - 1;
        // The generated export gets a writable view of one byte and two separate local outputs.
        let returned =
            unsafe { vive_traversal_visit(&mut cell.byte, 1, index as u64, &mut tag, &mut word) };
        cell.visits += 1;
        cell.index = index;
        cell.returned = returned;
        cell.tag = tag;
        cell.word = word;
    });
    let workers = std::thread::available_parallelism().unwrap().get();
    let (attempted, started) = unsafe { (attempts(), successes()) };
    println!("{workers} {attempted} {started}");
    for cell in backing {
        println!(
            "{} {} {} {} {} {}",
            cell.byte,
            cell.visits,
            cell.index,
            u8::from(cell.returned),
            cell.tag,
            cell.word
        );
    }
}

#[cfg(readonly_control)]
fn readonly() {
    let input = [0_u8];
    for_each_parallel(&input, |_, cell| *cell = 1);
}

#[cfg(overlap_control)]
fn overlap() {
    let mut input = [0_u8];
    for_each_parallel(&mut input, |_, cell| *cell = input[0]);
}

#[cfg(escape_control)]
fn escape() {
    let saved = std::sync::Mutex::new(None);
    for_each_parallel(&mut [0_u8], |_, cell| *saved.lock().unwrap() = Some(cell));
}
