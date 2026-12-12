// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod generated;

use std::io::{self, Read, Write};

extern "C" {
    fn vive_rewrite(bytes: *mut u8, len: usize, origin: u64, tag: *mut u64, word: *mut u64) -> bool;
    fn vive_visit(byte: *mut u8, len: usize, logical: u64, tag: *mut u64, word: *mut u64) -> bool;
    fn permit_workers(budget: u32);
    fn attempts() -> u32;
    fn successes() -> u32;
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let kind = args[1].as_str();
    let origin: u64 = args[2].parse().unwrap();
    let budget = args[3].parse().unwrap();
    let mut data = Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    let end = data.len() - 2;
    unsafe { permit_workers(budget) };
    if kind == "serial" {
        let window = &mut data[2..end];
        let (mut tag, mut word) = (u64::MAX, u64::MAX);
        assert!(unsafe { vive_rewrite(window.as_mut_ptr(), window.len(), origin, &mut tag, &mut word) });
        assert_eq!((tag, word), (0, window.len() as u64));
    } else {
        let mut cells: Vec<_> = data.iter().map(|&byte| (byte, 0_u32)).collect();
        generated::for_each_parallel(&mut cells[2..end], |offset, (byte, visits)| {
            let logical = origin + offset as u64;
            let arg = match kind {
                "bridge" => logical,
                "zero" => 0,
                "truncated" => logical as u8 as u64,
                _ => panic!("unknown route"),
            };
            let (mut tag, mut word) = (u64::MAX, u64::MAX);
            assert!(unsafe { vive_visit(byte, 1, arg, &mut tag, &mut word) });
            assert_eq!((tag, word), (0, u64::from(*byte)));
            *visits += 1;
        });
        for (offset, (byte, visits)) in cells.into_iter().enumerate() {
            assert_eq!(visits, u32::from((2..end).contains(&offset)));
            data[offset] = byte;
        }
    }
    // The subprocess performs one pass. Its actor counters start fresh; all workers joined.
    eprintln!("{} {} {}", std::thread::available_parallelism().unwrap(), unsafe { attempts() }, unsafe { successes() });
    io::stdout().write_all(&data).unwrap();
}
