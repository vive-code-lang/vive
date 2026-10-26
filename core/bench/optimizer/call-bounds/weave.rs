#[no_mangle]
pub extern "C" fn vive_weave(n: u64, first: u64, left_width: u64, right_width: u64,
                             _capacity: u64, result: &mut u64) -> bool {
    let src: Vec<_> = (0..n).map(|i| i + 17).collect();
    let mut dst = vec![0; n as usize];
    let mut middle = first;
    if first < n {
        middle += left_width.min(n - first);
        let stop = middle + right_width.min(n - middle);
        let left = &src[first as usize..middle as usize];
        let right = &src[middle as usize..stop as usize];
        let pairs = left.len().min(right.len());
        let (interleaved, tail) = dst[first as usize..stop as usize].split_at_mut(2 * pairs);
        for (pair, (a, b)) in interleaved.chunks_exact_mut(2).zip(left.iter().zip(right)) {
            pair.copy_from_slice(&[*a, *b]);
        }
        tail.copy_from_slice(if left.len() > pairs { &left[pairs..] } else { &right[pairs..] });
    }
    *result = dst.iter().fold(middle.wrapping_add(33), |acc, &x| acc.wrapping_mul(33).wrapping_add(x));
    true
}
