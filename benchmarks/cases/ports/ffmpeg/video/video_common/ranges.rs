// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
pub struct Span(pub usize, pub usize, pub bool);
pub fn admitted<const N: usize>(spans: [Span; N]) -> bool {
    for (i, a) in spans.iter().enumerate() {
        if a.1 == 0 { continue; }
        let Some(end) = a.0.checked_add(a.1 - 1) else { return false };
        if a.0 == 0 { return false; }
        for b in &spans[..i] {
            if b.1 > 0 && (a.2 || b.2) && a.0 <= b.0 + (b.1 - 1) && b.0 <= end { return false; }
        }
    }
    true
}
pub fn read<T>(ptr: *const T, n: usize) -> Span { Span(ptr as usize, n, false) }
pub fn write<T>(ptr: *mut T, n: usize) -> Span { Span(ptr as usize, n, true) }
pub fn result(ptr: *mut u64) -> Span { write(ptr, 8) }
