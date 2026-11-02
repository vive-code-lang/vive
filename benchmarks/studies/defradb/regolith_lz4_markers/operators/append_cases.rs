extern crate vive_regolith_lz4;
use vive_regolith_lz4::append_match;

fn main() {
    let mut frames = 0;
    let mut refusal = 0;
    for len in 0..=96usize {
        let seed: Vec<_> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
        for available in [0, 1, 7, 16, 31, 32, 63, 64, 65, 128, 257] {
            let cap = len + available;
            for start in [0, len/3, len.saturating_sub(1), len, usize::MAX] {
                for count in [0, 1, 7, 16, 31, 32, 33, 63, 64, 65, 127, 128, 257, usize::MAX] {
                    let mut data = Vec::with_capacity(cap);
                    data.extend_from_slice(&seed);
                    let actual_cap = data.capacity();
                    let original_ptr = data.as_ptr();
                    let ok = count == 0 || (start < len && count <= actual_cap-len);
                    let mut expected = seed.clone();
                    if ok {
                        for i in 0..count { expected.push(expected[start+i]); }
                    }
                    assert_eq!(append_match(&mut data,start,count).is_some(),ok);
                    assert_eq!(data,expected);
                    assert_eq!(data.as_ptr(),original_ptr);
                    assert_eq!(data.capacity(),actual_cap);
                    frames+=1;
                    refusal+=usize::from(!ok);
                }
            }
        }
    }
    println!("{frames} reserved-prefix cases, {refusal} refusals");
}
