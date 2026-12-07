// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view;

#[repr(C)]
pub struct Plane { first: u64, stride: u64 }

#[no_mangle]
pub unsafe extern "C" fn rust_strided_sum(left: *const Plane, right: *const Plane, out: *mut Plane,
    a: *const u8, na: usize, b: *const u8, nb: usize, dst: *mut u8, nd: usize,
    rows: u64, width: u64) -> bool {
    let size = std::mem::size_of::<Plane>();
    let readable = |p, n| view::valid(p,n) && view::disjoint(p,n,out as usize,size) &&
        view::disjoint(p,n,dst as usize,nd);
    if !left.is_aligned() || !right.is_aligned() || !out.is_aligned() ||
        !view::valid(out as usize,size) || !view::valid(dst as usize,nd) ||
        !view::disjoint(out as usize,size,dst as usize,nd) || !readable(left as usize,size) ||
        !readable(right as usize,size) || !readable(a as usize,na) || !readable(b as usize,nb) {
        return false;
    }
    let (left,right,out) = (&*left,&*right,&mut *out);
    for row in 0..rows {
        let start = |p: &Plane| row.checked_mul(p.stride)?.checked_add(p.first);
        let (Some(i), Some(j)) = (start(left),start(right)) else { return false };
        let k = out.first;
        if i > na as u64 || width > na as u64 - i || j > nb as u64 || width > nb as u64 - j ||
            k > nd as u64 || width > (nd as u64 - k) / 2 { return false; }
        if width != 0 {
            let x = std::slice::from_raw_parts(a.add(i as usize), width as usize);
            let y = std::slice::from_raw_parts(b.add(j as usize), width as usize);
            let sum = std::slice::from_raw_parts_mut(dst.add(k as usize), width as usize * 2);
            for ((x,y), out) in x.iter().zip(y).zip(sum.chunks_exact_mut(2)) {
                out.copy_from_slice(&(*x as u16 + *y as u16).to_le_bytes());
            }
        }
        let Some(next) = k.checked_add(out.stride) else { return false };
        out.first = next;
    }
    true
}
