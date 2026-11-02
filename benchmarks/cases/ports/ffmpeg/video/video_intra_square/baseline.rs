// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges { include!("ranges.rs"); }
use ranges::{admitted,write,result};

#[no_mangle]
pub unsafe extern "C" fn rust_video_intra_square(ptr: *mut u8, n: usize, origin: u64, stride: u64,
                                                  depth: u64, side: u64, mode: u64, count: *mut u64) -> bool {
    if !admitted([write(ptr,n),result(count)]) || !matches!(side,4|16) || mode > 6 ||
        (side == 4 && mode == 3) || !matches!(depth,8|9|10|12|14) { return false; }
    let unit = if depth == 8 {1} else {2};
    let width = side*unit;
    let negative = (stride as i64) < 0;
    let pitch = (stride as i64).unsigned_abs();
    let size = n as u64;
    if pitch < width || pitch%unit != 0 || width > size || origin > size-width { return false; }
    let room = if negative {origin} else {size-width-origin};
    if pitch > room/(side-1) { return false; }
    let top = matches!(mode,0|2|3|5);
    let left = matches!(mode,1|2|3|4);
    if top && pitch > (if negative {size-width-origin} else {origin}) {return false;}
    if left && (origin < unit || (negative && pitch > (origin-unit)/(side-1))) {return false;}
    if mode == 3 && origin.wrapping_sub(stride) < unit {return false;}
    let pixels = std::slice::from_raw_parts_mut(ptr,n);
    let at = |x:i64,y:i64| (origin as i64+y*(stride as i64)+x*(unit as i64)) as usize;
    let get = |p:&[u8],x,y| { let i=at(x,y); p[i] as i32 + if unit==2 {256*p[i+1] as i32} else {0} };
    let mut dx=0;
    let mut dy=0;
    let mut base=0;
    let mut fill=0;
    if mode==3 {
        for k in 1..=8 {
            dx+=k as i32*(get(pixels,7+k,-1)-get(pixels,7-k,-1));
            dy+=k as i32*(get(pixels,-1,7+k)-get(pixels,-1,7-k));
        }
        dx=(5*dx+32)>>6;
        dy=(5*dy+32)>>6;
        base=16*(get(pixels,15,-1)+get(pixels,-1,15)+1)-7*(dx+dy);
    } else if mode==6 {
        fill=1<<(depth-1);
    } else if mode>=2 {
        for k in 0..side as i64 {
            if top {fill+=get(pixels,k,-1);}
            if left {fill+=get(pixels,-1,k);}
        }
        let edge_count=side as i32*(top as i32+left as i32);
        fill=(fill+edge_count/2)/edge_count;
    }
    for y in 0..side as i64 {
        let i=at(0,y);
        if mode==0 {
            let start=at(0,-1);
            pixels.copy_within(start..start+width as usize,i);
            continue;
        }
        let row_fill=if mode==1 {get(pixels,-1,y)} else {fill};
        if unit==1 && mode!=3 {
            pixels[i..i+width as usize].fill(row_fill as u8);
            continue;
        }
        for x in 0..side as i64 {
            let v=if mode==3 {((base+y as i32*dy+x as i32*dx)>>5).clamp(0,(1<<depth)-1)} else {row_fill};
            let offset=at(x,y);
            pixels[offset]=v as u8;
            if unit==2 {pixels[offset+1]=(v>>8) as u8;}
        }
    }
    *count=side*side;
    true
}
