// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod ranges;
fn bits64(s: &[u8], big: bool) -> u64 {
    let b=s.try_into().unwrap();
    if big {u64::from_be_bytes(b)} else {u64::from_le_bytes(b)}
}
fn store(row: &mut [u8], value: f64, big: bool) {
    let b=if big {value.to_be_bytes()} else {value.to_le_bytes()};row.copy_from_slice(&b);
}
#[no_mangle]
pub unsafe extern "C" fn rust_ff_geq_integral_row(src: *const u8, ns: usize, above: *const u8, na: usize,
    row: *mut u8, nr: usize, element: u64, big: u64) -> bool {
    if !ranges::admitted([ranges::read(src,ns),ranges::read(above,na),ranges::write(row,nr)]) ||
       !matches!(element,1|2|4) || nr%8!=0 || ns!=(nr/8)*element as usize || (na!=0 && na!=nr) {return false;}
    if nr==0 {return true;}
    let source=std::slice::from_raw_parts(src,ns);let row=std::slice::from_raw_parts_mut(row,nr);
    let big=big!=0;let mut sum=0.0;
    for (src,dst) in source.chunks_exact(element as usize).zip(row.chunks_exact_mut(8)) {
        let value=match element {
            1 => src[0] as f64,
            2 => {let b=src.try_into().unwrap();(if big {u16::from_be_bytes(b)} else {u16::from_le_bytes(b)}) as f64},
            _ => {let b=src.try_into().unwrap();(if big {f32::from_be_bytes(b)} else {f32::from_le_bytes(b)}) as f64},
        };
        sum+=value;store(dst,sum,big);
    }
    if na!=0 {
        let prior=std::slice::from_raw_parts(above,na);
        for (dst,above) in row.chunks_exact_mut(8).zip(prior.chunks_exact(8)) {
            let v=f64::from_bits(bits64(dst,big))+f64::from_bits(bits64(above,big));store(dst,v,big);
        }
    }
    true
}
