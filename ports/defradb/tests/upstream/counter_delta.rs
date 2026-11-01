// Incoming counter payloads can carry any bit pattern, including signed NaNs.
use crdt::{CounterDelta, NumericKind};
use document::NormalValue;
use serde_json::json;

fn delta(kind: NumericKind, data: &[u8]) -> CounterDelta {
    serde_json::from_value(json!({
        "doc_id": [1], "field_name": "points", "priority": 1, "nonce": 0,
        "schema_version_id": "v1", "kind": kind, "data": data
    })).unwrap()
}

#[test]
fn positive_counter_preserves_negative_zero_and_nan_payloads() {
    for (kind, bytes) in [
        (NumericKind::Float32, 0x8000_0000_u32.to_be_bytes().to_vec()),
        (NumericKind::Float32, 0xff80_0001_u32.to_be_bytes().to_vec()),
        (NumericKind::Float64, 0x8000_0000_0000_0000_u64.to_be_bytes().to_vec()),
        (NumericKind::Float64, 0xfff8_0000_0000_0042_u64.to_be_bytes().to_vec()),
    ] {
        let value = delta(kind, &bytes).checked_value(kind, false).unwrap();
        let actual = match value {
            NormalValue::Float32(v) => v.to_be_bytes().to_vec(),
            NormalValue::Float64(v) => v.to_be_bytes().to_vec(),
            other => panic!("unexpected counter value: {other:?}"),
        };
        assert_eq!(actual, bytes);
    }
    let negative = delta(NumericKind::Float32, &0x8000_0001_u32.to_be_bytes());
    assert!(negative.checked_value(NumericKind::Float32, false).is_err());
    let NormalValue::Float32(v) = negative.checked_value(NumericKind::Float32, true).unwrap() else {
        panic!("expected Float32");
    };
    assert_eq!(v.to_bits(), 0x8000_0001);
}

#[test]
fn malformed_counter_reports_kind_before_width() {
    let counter = delta(NumericKind::Float32, &[0; 3]);
    let mismatch = counter.checked_value(NumericKind::Float64, false).unwrap_err();
    assert!(mismatch.to_string().contains("numeric kind mismatch for field 'points'"));
    let width = counter.checked_value(NumericKind::Float32, false).unwrap_err();
    assert!(width.to_string().contains("invalid Float32 data length: expected 4, got 3"));
}
