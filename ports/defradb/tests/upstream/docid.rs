use std::mem::discriminant;

use defra_core::doc_id::{validate_doc_id_str, DocIdFormatError, ParsedDocId};
use defra_core::types::DocId;
use multibase::Base;
use uuid::Uuid;

// Keep nonstandard UUID version and variant bits to detect normalization.
const BITS: [u8; 16] = [0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xf0, 0xde,
                        0xff, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77];
const HYPHENATED: &str = "12345678-9abc-f0de-ff11-223344556677";

fn check_id(id: ParsedDocId, expected: [u8; 16]) {
    assert_eq!(id.version(), 1);
    assert_eq!(id.uuid().as_bytes(), &expected);
    assert_eq!(id.to_bytes(), [&[1][..], &expected].concat());
    assert_eq!(id.to_string(), format!("bae-{}", Uuid::from_bytes(expected)));
}

fn assert_error(actual: DocIdFormatError, expected: &DocIdFormatError) {
    assert_eq!(discriminant(&actual), discriminant(expected), "{actual:?} vs {expected:?}");
    assert_eq!(actual.to_string(), expected.to_string());
}

fn text_error(text: &str, expected: &DocIdFormatError) {
    assert_error(ParsedDocId::from_string(text).unwrap_err(), expected);
    assert_error(validate_doc_id_str(text).unwrap_err(), expected);
}

fn text_with_version(version: &[u8], uuid: &str) -> String {
    format!("{}-{uuid}", multibase::encode(Base::Base16Lower, version))
}

#[test]
fn uuid_spellings_and_multibase_prefixes_canonicalize() {
    let uuids = [
        HYPHENATED.into(),
        HYPHENATED.to_uppercase(),
        HYPHENATED.replace('-', "").to_uppercase(),
        format!("{{{HYPHENATED}}}"),
        format!("urn:uuid:{HYPHENATED}"),
    ];
    let bases = [Base::Base32Lower, Base::Base32Upper, Base::Base32PadLower, Base::Base16Upper,
                 Base::Base58Btc, Base::Base64Pad, Base::Base64Url, Base::Identity];
    let versions = bases.map(|base| multibase::encode(base, [1]));
    // Identity prefix, version 1, then ignored UTF-8 before the separator.
    for prefix in versions.iter().map(String::as_str).chain(["\0\u{1}🧪"]) {
        for uuid in &uuids {
            let text = format!("{prefix}-{uuid}");
            assert!(validate_doc_id_str(&text).is_ok(), "{text:?}");
            check_id(ParsedDocId::from_string(&text).unwrap(), BITS);
            assert_eq!(DocId::new(text.clone()).unwrap().as_str(), text);
        }
    }
    for bits in [[0; 16], [0xff; 16], BITS] {
        check_id(ParsedDocId::from_bytes(&[&[1][..], &bits].concat()).unwrap(), bits);
    }
}

#[test]
fn overlong_version_uses_canonical_binary_offset_and_ignores_suffixes() {
    for width in 1..=10 {
        let mut version = vec![0x80; width];
        version[0] |= 1;
        version[width - 1] &= 0x7f;

        // Text only decodes the first LEB128 value from the version component.
        let text_version = [&version[..], &[0xff, 0x80]].concat();
        check_id(ParsedDocId::from_string(&text_with_version(&text_version, HYPHENATED)).unwrap(), BITS);

        // The Rust pin starts the binary UUID at the canonical width of 1,
        // even when several bytes encoded that version.
        let packet = [&version[..], &BITS, &[0xaa, 0xbb]].concat();
        let expected_uuid: [u8; 16] = packet[1..17].try_into().unwrap();
        for end in [17, width + 16, packet.len()] {
            check_id(ParsedDocId::from_bytes(&packet[..end]).unwrap(), expected_uuid);
        }
    }
}

#[test]
fn textual_error_order_preserves_decoder_and_narrow_version_errors() {
    use DocIdFormatError::{InvalidVersion, Malformed, Multibase, Uuid as UuidError};
    for input in ["", "?", "bae", "bae123456789"] {
        text_error(input, &Malformed);
    }
    for (input, expected) in [
        ("-bad", Multibase(multibase::Error::InvalidBaseString)),
        ("🧪-bad", Multibase(multibase::Error::UnknownBase('🧪'))),
        ("fxx-bad", Multibase(multibase::Error::InvalidBaseString)),
        ("b-bad", Malformed),
        // The pinned multibase library decodes this emoji payload as [4].
        ("🚀🪐-bad", InvalidVersion(4)),
    ] {
        text_error(input, &expected);
    }
    // [1, 255, 128] has URL-safe Base64 payload "Af-A". The first
    // hyphen is still the DocID separator, leaving an invalid "uAf".
    text_error(&format!("uAf-A-{HYPHENATED}"), &Multibase(multibase::Error::InvalidBaseString));
    for (raw, narrow) in [(vec![0], 0), (vec![2], 2), (vec![0x81, 0x80, 4], 1),
                          (vec![0xff, 0xff, 3], u16::MAX)] {
        let expected = InvalidVersion(narrow);
        text_error(&text_with_version(&raw, "not-a-uuid"), &expected);
        assert_error(ParsedDocId::from_bytes(&[&raw[..], &BITS].concat()).unwrap_err(), &expected);
    }
    for uuid in ["", "x", "not-a-uuid", "12345678-9abc-f0de-ff11-22334455667🧪", "--"] {
        text_error(&text_with_version(&[1], uuid), &UuidError(Uuid::parse_str(uuid).unwrap_err()));
    }
    for n in 0..=10 {
        text_error(&text_with_version(&vec![0x80; n], "bad"), &Malformed);
    }
}

#[test]
fn binary_minimum_and_tenth_leb128_byte() {
    use DocIdFormatError::{InvalidVersion, Malformed};
    for n in 0..17 {
        // Even an unsupported version is not interpreted on short packets.
        assert_error(ParsedDocId::from_bytes(&vec![2; n]).unwrap_err(), &Malformed);
    }
    assert_error(ParsedDocId::from_bytes(&[2; 17]).unwrap_err(), &InvalidVersion(2));
    assert_error(ParsedDocId::from_bytes(&[0x80; 17]).unwrap_err(), &Malformed);

    // Low bit set, seven zero payload bits in each intervening octet.
    // Octet ten can only legally terminate with 0 or 1. A following zero
    // cannot rescue an eleventh-byte terminator.
    for tenth in 0..=255 {
        let mut version = [0x80; 10];
        version[0] = 0x81;
        version[9] = tenth;
        let component = [&version[..], &[0]].concat();
        let text = text_with_version(&component, HYPHENATED);
        let binary = [&component[..], &BITS].concat();
        match tenth {
            0 => {
                check_id(ParsedDocId::from_string(&text).unwrap(), BITS);
                check_id(ParsedDocId::from_bytes(&binary).unwrap(), binary[1..17].try_into().unwrap());
            }
            _ => {
                let expected = if tenth == 1 { InvalidVersion(1) } else { Malformed };
                text_error(&text, &expected);
                assert_error(ParsedDocId::from_bytes(&binary).unwrap_err(), &expected);
            }
        }
    }
}
