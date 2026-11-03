// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view { include!("view.rs"); }
mod controls { include!("controls.rs"); }

#[no_mangle]
pub unsafe extern "C" fn rust_checked_byte_lanes(a: *const u8, na: usize, b: *const u8, nb: usize,
                                                 d: *mut u8, nd: usize, x: usize, y: usize,
                                                 pos: usize, stop: usize, reject: u64) -> bool {
    if !view::valid(a as usize, na) || !view::valid(b as usize, nb) || !view::valid(d as usize, nd)
        || !view::disjoint(a as usize, na, d as usize, nd) || !view::disjoint(b as usize, nb, d as usize, nd) {
        return false;
    }
    if stop <= pos { return true; }
    let count = (stop-pos).min(na.saturating_sub(x)).min(nb.saturating_sub(y)).min(nd.saturating_sub(pos));
    (count == 0 || controls::rust_sum(a.add(x), b.add(y), d.add(pos), count, reject)) && count == stop-pos
}
