//! Added parity harness; upstream tracked implementation files stay unchanged.
use document::stored::{StoredDocument, StoredField, ValueKind};
use std::collections::BTreeMap;

#[link(name = "vive_counter", kind = "static")]
unsafe extern "C" {
    fn bl_fn_merge_int64_operand(current: i64, increment: i64) -> i64;
}

fn candidate(current: i64, increment: i64) -> i64 {
    // Both parameters/results are scalar i64; the compiled function is pure.
    unsafe { bl_fn_merge_int64_operand(current, increment) }
}

fn candidate_bytes(current: &[u8], increment: &[u8]) -> Option<[u8; 8]> {
    let left = i64::from_be_bytes(current.try_into().ok()?);
    let right = i64::from_be_bytes(increment.try_into().ok()?);
    Some(candidate(left, right).to_be_bytes())
}

fn stored(value: i64, priority: u64) -> StoredDocument {
    StoredDocument {
        fields: BTreeMap::from([(7, StoredField {
            name: "counter".into(), kind: ValueKind::Int64, priority,
            value: value.to_be_bytes().to_vec(),
        })]),
    }
}

fn compare(current: i64, increment: i64) {
    let mut reference = stored(current, 5);
    reference.apply(stored(increment, 9)).expect("valid upstream merge");
    let value = candidate_bytes(&current.to_be_bytes(), &increment.to_be_bytes()).unwrap();
    let actual = stored(i64::from_be_bytes(value), 9);
    assert_eq!(reference, actual, "operand pair {current}, {increment}");
    assert_eq!(reference.encode().unwrap(), actual.encode().unwrap());
}

#[test]
fn counter_matches_pinned_stored_document() {
    let edges = [i64::MIN, i64::MIN + 1, -(1_i64 << 62), -2, -1, 0, 1, 2,
                 1_i64 << 62, i64::MAX - 2, i64::MAX];
    for a in edges { for b in edges { compare(a, b); } }
    let mut seed = 0xb172_2169_5d01_9af3_u64;
    for _ in 0..2048 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let a = seed as i64;
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        compare(a, seed as i64);
    }
}

#[test]
fn truncated_operands_are_rejected_before_ffi() {
    for size in [0, 1, 7, 9, 16] {
        let invalid = vec![0; size];
        let valid = 1_i64.to_be_bytes();
        assert_eq!(candidate_bytes(&invalid, &valid), None);
        assert_eq!(candidate_bytes(&valid, &invalid), None);
        let mut current = stored(0, 5);
        let mut increment = stored(1, 9);
        current.fields.get_mut(&7).unwrap().value = invalid.clone();
        assert!(current.apply(increment.clone()).is_none());
        let mut current = stored(0, 5);
        increment.fields.get_mut(&7).unwrap().value = invalid;
        assert!(current.apply(increment).is_none());
    }
}

#[test]
fn duplicate_delivery_still_requires_upstream_deduplication() {
    let mut reference = stored(100, 5);
    reference.apply(stored(7, 9)).unwrap();
    reference.apply(stored(7, 9)).unwrap();
    assert_eq!(reference, stored(candidate(candidate(100, 7), 7), 9));
    assert_eq!(candidate(candidate(100, 7), 7), 114);
}
