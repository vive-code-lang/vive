// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
extern "C" {
    fn vive_text_mark(phase: u64, tag: u64) -> bool;
    fn vive_text_elapsed(mode: u64, ticks: *mut u64) -> bool;
}
fn mark(phase: u64) { assert!(unsafe { vive_text_mark(phase, 0) }); }
unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] { std::slice::from_raw_parts(p, n) }
unsafe fn string(p: *const u8, n: usize) -> String { String::from_utf8(bytes(p, n).to_vec()).unwrap() }
