#![no_std]

#[no_mangle]
pub unsafe extern "C" fn colang_scan(data: *const u8, length: usize) -> usize {
    if length == 0 {
        return 0;
    }
    let mut input = core::slice::from_raw_parts(data, length);
    let mut frames = 0;
    while let Some((&width, tail)) = input.split_first() {
        let Some(rest) = tail.get(usize::from(width)..) else {
            return !(length - input.len());
        };
        input = rest;
        frames += 1;
    }
    frames
}
