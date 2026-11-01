use std::collections::BTreeSet;

use storage::corekv::Key;
use storage::keys::doc_id_index::{DocShortIDToDocIDAliasKey, DocShortIDToDocIDKey};
use storage::keys::utils::{
    decode_uvarint_ascending, decode_varint_ascending, encode_uvarint_ascending,
    encode_varint_ascending, uvarint_len,
};
use storage::Error;

// Rust keys::utils has its own wire format. The storage::encoding codec with
// a 0x88 zero marker is used for indexed field values.
fn canonical(value: u64) -> Vec<u8> {
    if value < 240 {
        return vec![value as u8];
    }
    if value < 2288 {
        let [page, low] = ((value - 240) as u16).to_be_bytes();
        return vec![0xf0 + page, low];
    }
    let bytes = value.to_be_bytes();
    let start = bytes.iter().position(|&byte| byte != 0).unwrap();
    let mut encoded = vec![0xff - start as u8];
    encoded.extend_from_slice(&bytes[start..]);
    encoded
}

fn signed(value: u64) -> i64 {
    (i128::from(i64::MIN) + i128::from(value)) as i64
}

#[test]
fn document_keys_omit_zero_ids_and_keep_the_alias_prefix() {
    for id in [0, 1, 239, 240, 2287, 2288, 65535, 65536, u64::MAX] {
        let mut segment = Vec::new();
        if id != 0 {
            segment.push(b'/');
            segment.extend(canonical(id));
        }
        let primary = [b"/d/s".as_slice(), &segment].concat();
        let alias = [b"/d/r".as_slice(), &segment, b"/"].concat();
        assert_eq!(DocShortIDToDocIDKey::new(id).bytes(), primary);
        assert_eq!(DocShortIDToDocIDAliasKey::short_id_prefix(id), alias);
        assert_eq!(DocShortIDToDocIDAliasKey::new(id, "doc").bytes(), [alias.as_slice(), b"doc"].concat());
    }
}

fn check_truncated(wire: &[u8]) {
    let message = if wire.is_empty() {
        "Empty buffer for uvarint decode"
    } else {
        "Buffer too short for its uvarint"
    };
    assert_eq!(uvarint_len(wire), None, "{wire:02x?}");
    for error in [decode_uvarint_ascending(wire).unwrap_err(), decode_varint_ascending(wire).unwrap_err()] {
        assert!(matches!(error, Error::Other(ref text) if text == message), "{wire:02x?}: {error}");
    }
}

fn check_wire(wire: &[u8], value: u64) {
    for size in 0..wire.len() {
        check_truncated(&wire[..size]);
    }
    for tail in [&[][..], &[0xfe, 0, 0xff][..]] {
        let input = [wire, tail].concat();
        let (rest, unsigned_value) = decode_uvarint_ascending(&input).unwrap();
        let (signed_rest, signed_value) = decode_varint_ascending(&input).unwrap();
        assert_eq!((rest, unsigned_value), (tail, value), "{input:02x?}");
        assert_eq!((signed_rest, signed_value), (tail, signed(value)), "{input:02x?}");
        assert_eq!(uvarint_len(&input), Some(wire.len()), "{input:02x?}");
    }
}

#[test]
fn decode_every_marker_including_noncanonical_forms() {
    for head in 0u8..=0xef {
        check_wire(&[head], u64::from(head));
    }
    for head in 0xf0..=0xf7 {
        for low in 0..=u8::MAX {
            check_wire(&[head, low], 240 + u64::from(u16::from_be_bytes([head - 0xf0, low])));
        }
    }
    for width in 1..=8 {
        // Small values exercise leading-zero encodings accepted by the pin.
        for pattern in [0u64, 1, 239, 240, 2287, 2288, 0x0102_0304_0580_fe7f, u64::MAX] {
            let bytes = pattern.to_be_bytes();
            let body = &bytes[8 - width..];
            let mut padded = [0; 8];
            padded[8 - width..].copy_from_slice(body);
            let wire = [&[0xf7 + width as u8][..], body].concat();
            check_wire(&wire, u64::from_be_bytes(padded));
        }
    }
}

#[test]
fn encode_canonical_keys_in_order_and_preserve_the_prefix() {
    let mut values: BTreeSet<u64> = (0..=2289).collect();
    let sign = 1u64 << 63;
    values.extend([sign - 2, sign - 1, sign, sign + 1, sign + 2, u64::MAX - 1, u64::MAX]);
    for shift in (8..64).step_by(8) {
        let power = 1u64 << shift;
        values.extend([power - 1, power, power + 1]);
    }
    // Include values whose interior bytes differ at each possible position.
    for shift in (0..64).step_by(8) {
        values.insert(0xfedc_ba98_7654_3210 ^ (0xff << shift));
    }
    let prefix = [b'/', 0, 0xff];
    let mut previous = Vec::new();
    for value in values {
        let wire = canonical(value);
        let expected = [&prefix[..], &wire].concat();
        let actual = encode_uvarint_ascending(prefix.to_vec(), value);
        assert_eq!(actual, expected, "{value}");
        assert_eq!(encode_varint_ascending(prefix.to_vec(), signed(value)), expected, "{value}");
        assert!(previous < actual, "{value}");
        previous = actual;
        check_wire(&wire, value);
    }
}
