#[cfg(not(target_pointer_width = "64"))] compile_error!("requires 64-bit target");
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
pub fn evaluate<'call>(mut v0: &'call [u8], mut v1: &'call [u8], mut v2: u64, mut v3: u64) -> Option<u64> {
let mut v4: u64 = 0;
let mut v5: u64 = 0;
'b10: {
'b9: {
'b8: {
'b7: {
'b1: {
'b0: {

}
v5 = 177u64; if v2 < v3 {
let tail = (v0.len() as u64).saturating_sub(v2);
if tail >= 6 {
let skip = (tail - 6) / 6 * 6;
if v3 - v2 <= skip + 6 { return Some(1u64); }
v2 += skip;
}
} else { return Some(1u64); }
break 'b1;
}
'loop1: loop {
'b6: {
'b5: {
'b4: {
'b3: {
'b2: {
'b1: {

}
if v2 < v3 { break 'b2; } break 'b7;
}
if let Some(b) = v0.get(v2 as usize..).and_then(|s| s.first_chunk::<2>()) { v5 = u64::from(u16::from_be_bytes(*b)); break 'b3; } break 'b9;
}
v2 = v2.wrapping_add(2u64); break 'b4;
}
if let Some(b) = v0.get(v2 as usize..).and_then(|s| s.first_chunk::<4>()) { v5 = u64::from(u32::from_le_bytes(*b)); break 'b5; } break 'b9;
}
v2 = v2.wrapping_add(4u64); break 'b6;
}
continue 'loop1;
}
}
v4 = 1u64; break 'b8;
}
return Some(v4);
}
v4 = v5; break 'b10;
}
return Some(v4);
}
