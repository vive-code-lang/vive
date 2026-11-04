#![crate_type="rlib"]
pub fn rounds(a: &u64, count: &u64) -> u64 {
    let mut value=*a;
    for i in 0..*count { value=value.rotate_left(5).wrapping_add(i).wrapping_mul(3); }
    value
}
#[inline]
pub fn rounds_hinted(a: &u64, count: &u64) -> u64 {
    let mut value=*a;
    for i in 0..*count { value=value.rotate_left(5).wrapping_add(i).wrapping_mul(3); }
    value
}
