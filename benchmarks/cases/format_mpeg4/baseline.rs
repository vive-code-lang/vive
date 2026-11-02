mod views;
use views::{admit, bytes, out, read};

#[no_mangle]
pub unsafe extern "C" fn rust_format_mpeg4(src: *const u8, n: usize, marker: *mut u64,
                                            count: *mut u64, second: *mut u64) -> bool {
    if !admit([read(src,n), out(marker), out(count), out(second)]) { return false; }
    let packet = bytes(src, n);
    let (mut pos, mut packed, mut vops, mut next) = (0, n, 0, n);
    while n - pos >= 4 {
        let Some(delta) = packet[pos + 2..n - 1].iter().position(|&b| b == 1) else { break };
        let start = pos + delta;
        if packet[start..start + 2] != [0, 0] { pos = start + 1; continue; }
        pos = start + 4;
        match packet[start + 3] {
            0xb6 => { vops += 1; if vops == 2 { next = start; } }
            0xb2 => {
                let stop = (pos + 256).min(n);
                if let Some(i) = packet[pos..stop].windows(2).position(|p| p == [b'p', 0]) {
                    packed = pos + i;
                }
            }
            _ => {}
        }
    }
    marker.write(packed as u64); count.write(vops); second.write(next as u64);
    true
}
