fn extend<T: Copy>(input: &[u8], output: &mut [u8], n: usize, cap: usize, first: usize, end: usize,
                   load: impl Fn(u64) -> Option<T>, bits: impl Fn(T) -> u64) -> Option<u64> {
    if n > cap || n > input.len() / 8 { return None; }
    let mut values = Vec::with_capacity(cap);
    for bytes in input[..8*n].chunks_exact(8) {
        values.push(load(u64::from_le_bytes(bytes.try_into().unwrap()))?);
    }
    let fits = first <= end && end <= n && end - first <= cap - n;
    if fits { values.extend_from_within(first..end); }
    for (i, &value) in values.iter().enumerate().rev() {
        output.get_mut(8*i..8*i+8)?.copy_from_slice(&bits(value).to_le_bytes());
    }
    Some(((values.len() as u64) << 1) | u64::from(fits))
}

#[no_mangle]
pub unsafe extern "C" fn rust_std_vector_scalar_bits(input: *const u8, bytes: usize, output: *mut u8, room: usize,
                                                      kind: u64, n: usize, cap: usize, first: usize, end: usize,
                                                      result: &mut u64) -> bool {
    let input = std::slice::from_raw_parts(input, bytes);
    let output = std::slice::from_raw_parts_mut(output, room);
    let value = match kind {
        0 => extend(input, output, n, cap, first, end, Some, |word| word),
        1 => extend(input, output, n, cap, first, end,
                    |word| u32::try_from(word).ok().map(f32::from_bits), |word| word.to_bits() as u64),
        _ => extend(input, output, n, cap, first, end, |word| Some(f64::from_bits(word)), f64::to_bits),
    };
    if let Some(word) = value { *result = word; true } else { false }
}
