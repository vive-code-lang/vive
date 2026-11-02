use std::slice;

#[repr(C)]
pub struct Record {
    key: u64,
    data: *mut u64,
    length: usize,
}

#[no_mangle]
pub unsafe extern "C" fn call_merge(
    records: *const Record, record_count: usize, input: *const u64, input_count: usize,
    output: *mut u64, output_count: usize, first: u64, middle: u64, end: u64,
) -> i32 {
    let rows = unsafe { slice::from_raw_parts(records, record_count) };
    let source = unsafe { slice::from_raw_parts(input, input_count) };
    let destination = unsafe { slice::from_raw_parts_mut(output, output_count) };
    let (middle, end) = (middle as usize, end as usize);
    let (mut left, mut right, mut written) = (first as usize, middle, first as usize);
    let left_limit = middle.min(source.len());
    let right_limit = end.min(source.len());
    if left < left_limit && right < right_limit && written < destination.len() {
        let (mut a, mut b) = (source[left], source[right]);
        let (Some(row_a), Some(row_b)) = (rows.get(a as usize), rows.get(b as usize)) else { return 0 };
        let (mut left_key, mut right_key) = (row_a.key, row_b.key);
        loop {
            if left_key <= right_key {
                destination[written] = a;
                written += 1;
                left += 1;
                if left == left_limit || written == destination.len() {
                    break;
                }
                a = source[left];
                let Some(row) = rows.get(a as usize) else { return 0 };
                left_key = row.key;
            } else {
                destination[written] = b;
                written += 1;
                right += 1;
                if right == right_limit || written == destination.len() {
                    break;
                }
                b = source[right];
                let Some(row) = rows.get(b as usize) else { return 0 };
                right_key = row.key;
            }
        }
    }
    if left < middle && right < end {
        return 0;
    }
    let (start, stop) = if left < middle { (left, middle) } else { (right, end) };
    if start >= stop {
        return 1;
    }
    let (Some(rest), Some(tail)) = (source.get(start..), destination.get_mut(written..)) else { return 0 };
    let count = (stop-start).min(rest.len()).min(tail.len());
    tail[..count].copy_from_slice(&rest[..count]);
    (count == stop-start) as i32
}
