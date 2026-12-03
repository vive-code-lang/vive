// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod view { include!("view.rs"); }

type Row = [u64; 49];

#[no_mangle]
pub unsafe extern "C" fn rust_typed_histogram(rows: *mut Row, count: usize, samples: *const u8, n: usize) -> bool {
    let Some(bytes) = count.checked_mul(std::mem::size_of::<Row>()) else { return false; };
    if (count != 0 && rows as usize % std::mem::align_of::<Row>() != 0)
        || !view::valid(rows as usize, bytes) || !view::valid(samples as usize, n)
        || !view::disjoint(rows as usize, bytes, samples as usize, n) {
        return false;
    }
    for i in 0..n {
        let code = *samples.add(i) as usize;
        let (channel, bin) = (code >> 6, code & 63);
        if channel >= count || bin >= 48 { return false; }
        let row = &mut *rows.add(channel);
        row[1 + bin] = row[1 + bin].wrapping_add(1);
        row[0] = row[0].wrapping_add(1);
    }
    true
}
