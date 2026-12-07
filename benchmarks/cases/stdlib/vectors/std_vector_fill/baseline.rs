// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pair { left: u32, right: u32 }

#[repr(C)]
pub struct Span { start: u64, pick: u64, value: Pair }

#[no_mangle]
pub unsafe extern "C" fn rust_std_vector_fill(
    count: u64, fresh: u64, spans: *const Span, n: usize, seen: *mut Pair, m: usize,
) -> bool {
    let count = count as usize;
    let mut row = vec![Pair { left: 1, right: 3 }; 2 * count];
    for (i, span) in std::slice::from_raw_parts(spans, n).iter().enumerate() {
        let start = span.start as usize;
        if start > count { return false; }
        if fresh != 0 {
            row.truncate(start);
            row.resize(start + count, span.value);
        } else {
            row[start..start + count].fill(span.value);
        }
        if span.pick as usize >= row.len() || i >= m { return false; }
        seen.add(i).write(row[span.pick as usize]);
    }
    true
}
