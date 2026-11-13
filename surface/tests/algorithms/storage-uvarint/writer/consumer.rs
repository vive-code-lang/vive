use storage::keys::utils::{decode_uvarint_ascending, encode_uvarint_ascending};

#[test]
fn concatenate_keys_in_a_resident_vec_and_borrow_each_suffix() {
    let mut bytes = Vec::with_capacity(48);
    bytes.extend_from_slice(&[0xa5, 0x3c]);
    let allocation = bytes.as_ptr();
    for value in [239, 240, 2287, 2288, u64::MAX] {
        bytes = encode_uvarint_ascending(bytes, value);
    }
    assert_eq!(bytes.as_ptr(), allocation);
    assert_eq!(
        bytes,
        [0xa5, 0x3c, 0xef, 0xf0, 0, 0xf7, 0xff, 0xf9, 8, 0xf0,
         0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
    );
    let mut tail = &bytes[2..];
    for (value, offset) in [(239, 3), (240, 5), (2287, 7), (2288, 10), (u64::MAX, 19)] {
        let (rest, decoded) = decode_uvarint_ascending(tail).unwrap();
        assert_eq!(decoded, value);
        assert_eq!(rest.as_ptr(), bytes[offset..].as_ptr());
        tail = rest;
    }
    assert!(tail.is_empty());

    let mut tight = Vec::with_capacity(3);
    tight.extend_from_slice(&[0xa5, 0x3c]);
    let original = tight.as_ptr();
    let tight = encode_uvarint_ascending(tight, 239);
    assert_eq!(tight, [0xa5, 0x3c, 0xef]);
    assert_eq!(tight.as_ptr(), original);
}

#[test]
fn canonicalize_a_long_value_with_redundant_leading_zeroes() {
    let input = [0xff, 0, 0, 0, 0, 0, 0, 0, 239, 0x35];
    let (tail, value) = decode_uvarint_ascending(&input).unwrap();
    assert_eq!(tail.as_ptr(), input[9..].as_ptr());
    assert_eq!(encode_uvarint_ascending(vec![0x12], value), [0x12, 0xef]);
}
