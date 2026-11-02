#[cfg(not(target_pointer_width = "64"))] compile_error!("requires 64-bit target");
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
pub fn evaluate<'call>(mut v0: &'call [u8]) -> Option<(u64, u64)> {
let mut v1: u64 = 0;
let mut v2: u64 = 0;
let mut v3: u64 = 0;
let mut v4: u64 = 0;
'b5: {
'b4: {
'b3: {
'b2: {
'b1: {
'b0: {

}
if let Some(b) = v0.get(0u64 as usize..).and_then(|s| s.first_chunk::<4>()) { v3 = u64::from(u32::from_be_bytes(*b)); break 'b1; } break 'b5;
}
if let Some(b) = v0.get(4u64 as usize..).and_then(|s| s.first_chunk::<8>()) { v4 = u64::from(u64::from_be_bytes(*b)); break 'b2; } break 'b5;
}
v1 = v3; break 'b3;
}
v2 = v4; break 'b4;
}
return Some((v1, v2));
}
return None;
}
