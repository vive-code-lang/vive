// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;

const fn sample(code: usize, a: bool) -> i32 {
    let field = code ^ if a { 0x55 } else { 0xff };
    let seg = (field >> 4) & 7;
    let q = (field & 15) as i32;
    let magnitude = if a {
        if seg == 0 { 16*q + 8 } else { (16*q + 264) << (seg - 1) }
    } else { ((8*q + 132) << seg) - 132 };
    if code & 128 != 0 { magnitude } else { -magnitude }
}
struct Law { decode: [i16; 256], encode: [u8; 16384] }
const fn law(a: bool) -> Law {
    let mut t = Law { decode: [0;256], encode: [0;16384] };
    let mask = if a { 0xd5 } else { 0xff };
    let mut i=0;
    while i<256 { t.decode[i]=sample(i,a) as i16; i+=1; }
    let mut grid=0;
    i=0;
    while i<128 {
        let stop=if i==127 {8192} else {((sample(i^mask,a)+sample((i+1)^mask,a)+4)/8) as usize};
        while grid<stop {
            t.encode[8192+grid]=(i^mask) as u8;
            if grid!=0 { t.encode[8192-grid]=(i^mask^128) as u8; }
            grid+=1;
        }
        i+=1;
    }
    t.encode[0]=t.encode[1];
    t
}
static LAWS: [Law;2] = [law(false),law(true)];

#[no_mangle]
pub unsafe extern "C" fn rust_audio_convert(src: *const u8, n: usize, dst: *mut u8,
                                            cap: usize, mode: u64, written: &mut u64) -> bool {
    let (input,output)=[(1,2),(1,2),(2,1),(2,1),(3,4),(4,3)][mode as usize];
    if n%input != 0 || n/input > cap/output { return false; }
    let size=n/input*output;
    let src=unsafe { slice::from_raw_parts(src,n) };
    let dst=unsafe { slice::from_raw_parts_mut(dst,size) };
    match mode {
        0|1 => for (&code,out) in src.iter().zip(dst.chunks_exact_mut(2)) {
            out.copy_from_slice(&LAWS[mode as usize].decode[code as usize].to_le_bytes());
        },
        2|3 => for (s,out) in src.chunks_exact(2).zip(dst.iter_mut()) {
            let x=u16::from_le_bytes([s[0],s[1]])^0x8000;
            *out=LAWS[mode as usize-2].encode[(x>>2) as usize];
        },
        4 => for (s,out) in src.chunks_exact(3).zip(dst.chunks_exact_mut(4)) {
            out.copy_from_slice(&[0,s[2],s[1],s[0]]);
        },
        _ => for (s,out) in src.chunks_exact(4).zip(dst.chunks_exact_mut(3)) {
            out.copy_from_slice(&[s[3],s[2],s[1]]);
        },
    }
    *written=size as u64;
    true
}
