// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;

fn width(value: u64) -> usize {
    match value { 0..=23 => 0, 24..=255 => 1, 256..=65535 => 2, 65536..=4294967295 => 4, _ => 8 }
}

struct Writer<'a> { buf: &'a mut [u8], at: usize }
impl Writer<'_> {
    fn bytes(&mut self, data: &[u8]) {
        self.buf[self.at..self.at + data.len()].copy_from_slice(data);
        self.at += data.len();
    }
    fn head(&mut self, major: u8, value: u64) {
        let n = width(value);
        let tag = match n { 0 => value as u8, 1 => 24, 2 => 25, 4 => 26, _ => 27 };
        self.bytes(&[(major << 5) | tag]);
        self.bytes(&value.to_be_bytes()[8 - n..]);
    }
    fn text(&mut self, data: &[u8]) -> bool {
        if std::str::from_utf8(data).is_err() { return false }
        self.head(3, data.len() as u64);
        self.bytes(data);
        true
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_db_lww_field(field: *const u8, f: usize, version: *const u8, v: usize,
                                           data: *const u8, n: usize, priority: u64,
                                           out: *mut u8, cap: usize, used: *mut u64) -> bool {
    let inputs = [(field,f),(version,v),(data,n)];
    if !byte_abi::with_result(out, cap, used) ||
        inputs.iter().any(|&(p,len)| !byte_abi::with_result(p,len,used) || !byte_abi::disjoint(p,len,out,cap)) {
        return false
    }
    let mut room = cap.checked_sub(57);
    for (value,payload) in [(n as u64,n),(priority,0),(f as u64,f),(v as u64,v)] {
        room = room.and_then(|r| r.checked_sub(1 + width(value))) .and_then(|r| r.checked_sub(payload));
    }
    if room.is_none() { return false }
    let read = |p,len| if len == 0 { &[] } else { std::slice::from_raw_parts(p,len) };
    let mut w = Writer { buf: std::slice::from_raw_parts_mut(out,cap), at: 0 };
    w.bytes(b"\xa1\x65delta\xa1\x63lww\xa4\x64data");
    w.head(2,n as u64); w.bytes(read(data,n));
    w.bytes(b"\x68priority"); w.head(0,priority);
    w.bytes(b"\x69fieldName");
    if !w.text(read(field,f)) { return false }
    w.bytes(b"\x73collectionVersionID");
    if !w.text(read(version,v)) { return false }
    *used = w.at as u64;
    true
}
