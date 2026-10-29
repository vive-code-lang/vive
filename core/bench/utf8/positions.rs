// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

extern "C" {
    fn vive_raw_first(p: *const u8, n: usize, out: *mut u64) -> bool;
    fn vive_refusal_first(p: *const u8, n: usize, out: *mut u64) -> bool;
    fn vive_raw_mutable_input(p: *mut u8, n: usize, out: *mut u64) -> bool;
    fn vive_raw_window(p: *const u8, n: usize, start: u64, count: u64, out: *mut u64) -> bool;
    fn vive_raw_related_window(p: *const u8, n: usize, start: u64, count: u64, out: *mut u64) -> bool;
    fn vive_right_first(a: *const u8, n: usize, b: *const u8, m: usize, out: *mut u64) -> bool;
}

fn first(bytes: &[u8]) -> Option<u64> {
    std::str::from_utf8(bytes).ok()?.as_bytes().first().copied().map(u64::from)
}

fn observe(
    cases: &mut BufWriter<File>,
    root: &str,
    bytes: &[u8],
    range: (u64, u64),
    expected: Option<u64>,
    run: impl FnOnce(*mut u64) -> bool,
) {
    let sentinel = u64::MAX - 11;
    let mut output = sentinel;
    let ok = run(&mut output);
    assert_eq!((ok, output), (expected.is_some(), expected.unwrap_or(sentinel)), "{root} {bytes:?} {range:?}");
    write!(cases, "{root} {} {} {}", range.0, range.1, expected.map_or(-1, |v| v as i64)).unwrap();
    for byte in bytes { write!(cases, " {byte}").unwrap(); }
    writeln!(cases).unwrap();
}

fn main() {
    let mut cases = BufWriter::new(File::create(env::args_os().nth(1).unwrap()).unwrap());
    for bytes in [
        &[][..], &[0], b"a", &[0xff, 0x61], &[0xc3, 0xa9], &[0xc2],
        &[0xa9], &[0xe0, 0x80, 0x80], &[0xf0, 0x9f, 0x92, 0xa9],
        &[0xf4, 0x8f, 0xbf, 0xbf], &[0x61, 0xc3, 0xa9, 0xff],
    ] {
        let len = bytes.len();
        let p = if len == 0 { std::ptr::null() } else { bytes.as_ptr() };
        let valid = first(bytes);
        for (name, read) in [("raw_first", vive_raw_first as unsafe extern "C" fn(_, _, _) -> _),
                             ("refusal_first", vive_refusal_first)] {
            observe(&mut cases, name, bytes, (0, 0), valid, |out| unsafe { read(p, len, out) });
        }
        let mut copy = bytes.to_vec();
        let writable = if len == 0 { std::ptr::null_mut() } else { copy.as_mut_ptr() };
        observe(&mut cases, "raw_mutable_input", bytes, (0, 0), valid, |out| unsafe {
            vive_raw_mutable_input(writable, len, out)
        });
        assert_eq!(bytes, &copy);
        let offsets = (0..=len as u64 + 1).chain([u64::MAX]);
        for start in offsets.clone() {
            for count in offsets.clone() {
                let slice = start.checked_add(count).and_then(|end| bytes.get(start as usize..end as usize));
                observe(&mut cases, "raw_window", bytes, (start, count), slice.and_then(first), |out| unsafe {
                    vive_raw_window(p, len, start, count, out)
                });
                let related = slice.and_then(|s| valid.map(|v| v + s.len() as u64));
                observe(&mut cases, "raw_related_window", bytes, (start, count), related, |out| unsafe {
                    vive_raw_related_window(p, len, start, count, out)
                });
            }
        }
    }
    let left = b"a";
    for (a, b) in [
        (&[0xff, 0x61][..], &b"a"[..]), (&[][..], &[0xc3, 0xa9][..]),
        (&left[..], &b"b"[..]), (&left[..], &left[..]), (&left[..], &[][..]),
    ] {
        let expected = std::str::from_utf8(a).ok().and_then(|_| first(b));
        let mut out = u64::MAX;
        let ok = unsafe { vive_right_first(a.as_ptr(), a.len(), b.as_ptr(), b.len(), &mut out) };
        assert_eq!((ok, out), (expected.is_some(), expected.unwrap_or(u64::MAX)));
    }
}
