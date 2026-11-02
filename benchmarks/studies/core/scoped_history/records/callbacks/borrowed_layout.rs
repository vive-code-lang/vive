#[cfg(not(target_pointer_width = "64"))] compile_error!("requires 64-bit target");
#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]
#[inline]
pub fn evaluate<'call>(mut v0: &'call [u8]) -> Option<u64> {
let mut v1: u64 = 0;
let mut v2: u64 = 0;
let mut v3: u64 = 0;
let mut v4: u64 = 0;
'b12: {
'b11: {
'b3: {
'b2: {
'b1: {
'b0: {

}
v2 = v0.len() as u64; break 'b1;
}
if v2 == 0u64 { break 'b11; } break 'b2;
}
v3 = 0u64; break 'b3;
}
if v3 >= v2 { return Some(1u64); }
let distance = v2 - v3;
let bytes = v0.len() as u64;
let complete = if v2 == bytes {
let last = distance % 12;
last == 0
} else {
let tail = bytes.saturating_sub(v3);
let fitted = if tail < 12 { 0 } else { 1 + (tail - 12) / 12 };
distance.div_ceil(12) <= fitted
};
if complete { return Some(1u64); }
return Some(0u64);
}
v1 = 0u64; break 'b12;
}
return Some(v1);
}
