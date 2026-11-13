pub(super) fn key(id: u64, alias: bool) -> Vec<u8> {
    let mut bytes = [0u8; 15];
    let (tag, used) = vive_doc_builder::evaluate(&mut bytes, id, u64::from(alias))
        .expect("fixed document key buffer");
    assert_eq!(tag, 0, "canonical document key fits the buffer");
    bytes[..used as usize].to_vec()
}
