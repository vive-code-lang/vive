// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[derive(Clone, Copy)]
struct Grid {
    start: u64,
    width: u64,
    rows: u64,
    pitch: u64,
}

impl Grid {
    fn end(self) -> Option<u64> {
        if self.pitch > i64::MAX as u64 || (self.rows > 1 && self.width > self.pitch) {
            return None;
        }
        let span = (self.rows - 1) as u128 * self.pitch as u128 + self.width as u128;
        u64::try_from(self.start as u128 + span).ok()
    }

    fn overlaps_periodic(self, sparse: Grid) -> bool {
        let first_end = sparse.start + sparse.width;
        let j = if first_end <= self.start {
            if sparse.rows == 1 { return false; }
            (self.start - first_end) / sparse.pitch + 1
        } else {
            0
        };
        if j >= sparse.rows { return false; }
        let first = sparse.start + j * sparse.pitch;
        let limit = first + sparse.width;
        if self.rows == 1 {
            return self.start < limit && first < self.start + self.width;
        }
        let i = ((first.saturating_sub(self.start)) / self.pitch).min(self.rows - 1);
        let row = self.start + i * self.pitch;
        (row < limit && first < row + self.width) || (i + 1 < self.rows && row + self.pitch < limit)
    }
}

fn relation(mut a: Grid, mut b: Grid) -> Option<u64> {
    if a.width == 0 || b.width == 0 || a.rows == 0 || b.rows == 0 {
        return Some(0);
    }
    let ae = a.end()?;
    let be = b.end()?;
    if ae <= b.start || be <= a.start { return Some(0); }
    if b.rows == 1 || (a.rows != 1 && a.pitch > b.pitch) {
        std::mem::swap(&mut a, &mut b);
    }
    if a.rows == 1 || b.pitch % a.pitch == 0 {
        return Some(if a.overlaps_periodic(b) { 2 } else { 1 });
    }
    loop {
        let (earlier, later) = if a.start <= b.start { (&mut a, &b) } else { (&mut b, &a) };
        if earlier.start + earlier.width > later.start { return Some(2); }
        earlier.rows -= 1;
        if earlier.rows == 0 { return Some(1); }
        earlier.start += earlier.pitch;
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_opt_stride_relation(left: u64, width: u64, rows: u64, pitch: u64,
    right: u64, right_width: u64, right_rows: u64, right_pitch: u64, result: *mut u64) -> bool {
    let left = Grid { start: left, width, rows, pitch };
    let right = Grid { start: right, width: right_width, rows: right_rows, pitch: right_pitch };
    if let (Some(kind), Some(output)) = (relation(left, right), result.as_mut()) {
        *output = kind;
        true
    } else {
        false
    }
}
