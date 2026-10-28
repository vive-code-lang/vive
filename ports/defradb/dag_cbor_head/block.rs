use defra_core::{Block, CrdtDelta, LwwDeltaPayload};

#[test]
fn writes_the_preferred_head_for_a_255_byte_field_payload() {
    let data = serde_ipld_dagcbor::to_vec(&"x".repeat(253)).unwrap();
    assert_eq!(data.len(), 255);
    let block = Block::new(
        CrdtDelta::Lww(LwwDeltaPayload {
            field_name: "v".into(),
            priority: 1,
            schema_version_id: "schema".into(),
            data,
        }),
        Vec::new(),
        Vec::new(),
    );
    let preferred = serde_ipld_dagcbor::to_vec(&block).unwrap();
    let encoded = block.to_dag_cbor().unwrap();
    assert_eq!(encoded, preferred);
}
