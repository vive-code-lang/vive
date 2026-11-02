#[cfg(not(target_pointer_width = "64"))] compile_error!("requires 64-bit target");
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
fn vive_worker_0<'call>(mut v0: &'call [u8], mut v1: u64, mut v2: u64, mut v3: u64) -> (bool, u64) {
let mut v4: u64 = 0;
let mut v5: u64 = 0;
let mut v6: u64 = 0;
#[inline(never)]
fn vive_prefix_1(bytes: &[u8], v3: u64) -> usize {
let (blocks, tail) = bytes.as_chunks::<32>();
if let Some((index, block)) = blocks.iter().enumerate().find(|(_,block)| block.iter().fold(0u8, |mask, &b| mask | u8::from(u64::from(b) == 40u64) | u8::from(u64::from(b) == 41u64) | u8::from(v3 <= 255 && b == (v3 as u8))) != 0) {
let lanes = block.iter().enumerate().fold(0u32, |word, (lane, &b)| word | (u32::from(u8::from(u64::from(b) == 40u64) | u8::from(u64::from(b) == 41u64) | u8::from(v3 <= 255 && b == (v3 as u8))) << lane));
return index * 32 + lanes.trailing_zeros() as usize;
}
blocks.len() * 32 + tail.iter().position(|&b| !(!(u64::from(b) == 40u64) && (!(u64::from(b) == 41u64) && ((v3 > 255 || !(b == (v3 as u8))))))).unwrap_or(tail.len())
}
'b10: {
'b9: {
'b8: {
'b1: {
'b0: {

}
v5 = v1; break 'b1;
}
let start = v5 as usize; let end = v2 as usize;
if start >= end { break 'b8; }
let stop = end.min(v0.len());
if let Some(bytes) = v0.get(start..stop) {
let offset = if bytes.len() < 32 { bytes.iter().position(|&b| !(!(u64::from(b) == 40u64) && (!(u64::from(b) == 41u64) && (!(u64::from(b) == v3))))).unwrap_or(bytes.len()) } else if let Some(i) = bytes.first_chunk::<4>().and_then(|part| part.iter().position(|&b| !(!(u64::from(b) == 40u64) && (!(u64::from(b) == 41u64) && (!(u64::from(b) == v3)))))) { i } else { vive_prefix_1(bytes, v3) };
if let Some(&byte) = bytes.get(offset) { v6 = u64::from(byte); v5 += offset as u64; break 'b8; }
if let Some(&last) = bytes.last() { v6 = u64::from(last); v5 = stop as u64; }
}
if v5 == end as u64 { break 'b8; } break 'b10;
}
v4 = v5; break 'b9;
}
return (true, v4);
}
return (false, v4);
}
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
fn vive_worker_1<'call>(mut v0: &'call [u8], mut v1: &'call [u8]) -> (bool, u64) {
let mut v2: u64 = 0;
let mut v3: u64 = 0;
let mut v4: u64 = 0;
let mut v5: u64 = 0;
let mut v6: u64 = 0;
let mut v7: u64 = 0;
let mut v8: u64 = 0;
let mut v9: u64 = 0;
'b29: {
'b28: {
'b27: {
'b26: {
'b25: {
'b24: {
'b23: {
'b22: {
'b21: {
'b20: {
'b14: {
'b7: {
'b6: {
'b5: {
'b4: {
'b3: {
'b2: {
'b1: {
'b0: {

}
v3 = v0.len() as u64; break 'b1;
}
v4 = v1.len() as u64; break 'b2;
}
v6 = 0u64; break 'b3;
}
if v3 < v4 { break 'b4; } break 'b6;
}
v5 = v3; break 'b5;
}
break 'b7;
}
v5 = v4; break 'b7;
}
'loop7: loop {
'b13: {
'b12: {
'b11: {
'b10: {
'b9: {
'b8: {
'b7: {

}
v7 = v5.wrapping_sub(v6); break 'b8;
}
if v7 < 8u64 { break 'b14; } break 'b9;
}
if let Some(b) = v0.get(v6 as usize..).and_then(|s| s.first_chunk::<8>()) { v8 = u64::from(u64::from_be_bytes(*b)); break 'b10; } break 'b29;
}
if let Some(b) = v1.get(v6 as usize..).and_then(|s| s.first_chunk::<8>()) { v9 = u64::from(u64::from_be_bytes(*b)); break 'b11; } break 'b29;
}
if v8 == v9 { break 'b12; } break 'b20;
}
v6 = v6.wrapping_add(8u64); break 'b13;
}
continue 'loop7;
}
}
'loop14: loop {
'b19: {
'b18: {
'b17: {
'b16: {
'b15: {
'b14: {

}
if v6 == v5 { break 'b21; } break 'b15;
}
if let Some(b) = v0.get(v6 as usize..).and_then(|s| s.first_chunk::<1>()) { v8 = u64::from(b[0]); break 'b16; } break 'b29;
}
if let Some(b) = v1.get(v6 as usize..).and_then(|s| s.first_chunk::<1>()) { v9 = u64::from(b[0]); break 'b17; } break 'b29;
}
if v8 == v9 { break 'b18; } break 'b20;
}
v6 = v6.wrapping_add(1u64); break 'b19;
}
continue 'loop14;
}
}
if v8 < v9 { break 'b23; } break 'b27;
}
if v3 == v4 { break 'b25; } break 'b22;
}
if v3 < v4 { break 'b23; } break 'b27;
}
v2 = 0u64; break 'b24;
}
return (true, v2);
}
v2 = 1u64; break 'b26;
}
return (true, v2);
}
v2 = 2u64; break 'b28;
}
return (true, v2);
}
return (false, v2);
}
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
fn vive_worker_2<'call>(mut v0: &'call [u8], mut v1: &'call [u8]) -> (bool, u64) {
let mut v2: u64 = 0;
let mut v3: u64 = 0;
let mut v4: u64 = 0;
let mut v5: u64 = 0;
'b8: {
'b7: {
'b6: {
'b5: {
'b4: {
'b3: {
'b2: {
'b1: {
'b0: {

}
v3 = v0.len() as u64; break 'b1;
}
v4 = v1.len() as u64; break 'b2;
}
if v3 == v4 { break 'b3; } break 'b6;
}
let (ok, r2) = vive_worker_1(v0, v1); v5 = r2; if ok { break 'b4; } break 'b8;
}
v2 = if v5 == 1u64 { 1u64 } else { 0u64 }; break 'b5;
}
return (true, v2);
}
v2 = 0u64; break 'b7;
}
return (true, v2);
}
return (false, v2);
}
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
pub fn evaluate<'call>(mut v0: &'call [u8], mut v1: &'call [u8]) -> Option<u64> {
let mut v2: u64 = 0;
let mut v3: u64 = 0;
let mut v4: u64 = 0;
let mut v5: u64 = 0;
let mut v6: u64 = 0;
let mut v7: u64 = 0;
let mut v8: u64 = 0;
let mut v9: u64 = 0;
let mut v10: u64 = 0;
let mut v11: u64 = 0;
let mut v12: u64 = 0;
'b32: {
'b31: {
'b30: {
'b7: {
'b6: {
'b5: {
'b4: {
'b3: {
'b2: {
'b1: {
'b0: {

}
v3 = v0.len() as u64; break 'b1;
}
v4 = v1.len() as u64; break 'b2;
}
v7 = 0u64; break 'b3;
}
v10 = 0u64; break 'b4;
}
v5 = 0u64; break 'b5;
}
if v4 == 0u64 { break 'b7; } break 'b6;
}
if let Some(b) = v1.get(0u64 as usize..).and_then(|s| s.first_chunk::<1>()) { v5 = u64::from(b[0]); break 'b7; } break 'b32;
}
'loop7: loop {
'b29: {
'b28: {
'b27: {
'b26: {
'b25: {
'b24: {
'b23: {
'b22: {
'b21: {
'b20: {
'b19: {
'b18: {
'b17: {
'b16: {
'b15: {
'b14: {
'b13: {
'b12: {
'b11: {
'b10: {
'b9: {
'b8: {
'b7: {

}
if v7 < v3 { break 'b8; } break 'b30;
}
if v4 == 0u64 { break 'b14; } break 'b9;
}
v6 = if v10 == 0u64 { v5 } else { 256u64 }; break 'b10;
}
let (ok, r4) = vive_worker_0(v0, v7, v3, v6); v8 = r4; if ok { break 'b11; } break 'b32;
}
v7 = v8; break 'b12;
}
break 'b13;
}
if v7 < v3 { break 'b14; } break 'b30;
}
if let Some(b) = v0.get(v7 as usize..).and_then(|s| s.first_chunk::<1>()) { v9 = u64::from(b[0]); break 'b15; } break 'b32;
}
if v9 == 40u64 { break 'b16; } break 'b18;
}
v10 = v10.wrapping_add(1u64); break 'b17;
}
break 'b20;
}
if v9 == 41u64 { break 'b19; } break 'b21;
}
v10 = v10.wrapping_sub(1u64); break 'b20;
}
v10 = v10 & 4294967295u64; break 'b28;
}
if v10 == 0u64 { break 'b22; } break 'b28;
}
v11 = v3.wrapping_sub(v7); break 'b23;
}
if v4 <= v11 { break 'b24; } break 'b28;
}
let Some(child0) = v0.get(v7 as usize..).and_then(|tail| tail.get(..v4 as usize)) else { break 'b32; }; let child0 = if child0.is_empty() { &v0[..0] } else { child0 }; let (ok, r2) = vive_worker_2(child0, v1); v12 = r2; if ok { break 'b25; } break 'b32;
}
if v12 == 0u64 { break 'b26; } break 'b30;
}
break 'b27;
}
break 'b28;
}
v7 = v7.wrapping_add(1u64); break 'b29;
}
continue 'loop7;
}
}
v2 = v7; break 'b31;
}
return Some(v2);
}
return None;
}
