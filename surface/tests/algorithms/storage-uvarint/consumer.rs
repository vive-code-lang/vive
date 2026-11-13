use storage::keys::doc_id_index::{decode_doc_short_id_prefix, doc_short_id_len};
use storage::keys::utils::{decode_uvarint_ascending, decode_varint_ascending};

#[test]
fn signed_unsigned_and_document_readers_borrow_the_original_suffix() {
    let raw = [11, 0xf9, 8, 0xf0, 34, 77, 12];
    let input = &raw[1..6];
    let (unsigned_tail, value) = decode_uvarint_ascending(input).unwrap();
    let (signed_tail, signed) = decode_varint_ascending(input).unwrap();
    let (doc_tail, id) = decode_doc_short_id_prefix(input).unwrap();

    assert_eq!(value, 2288);
    assert_eq!(signed, i64::MIN + 2288);
    assert_eq!(id, value);
    for tail in [unsigned_tail, signed_tail, doc_tail] {
        assert_eq!(tail, &[34, 77]);
        assert_eq!(tail.as_ptr(), input[3..].as_ptr());
    }
    let (empty, _) = decode_uvarint_ascending(&input[..3]).unwrap();
    assert!(empty.is_empty());
    assert_eq!(empty.as_ptr(), input[3..].as_ptr());

    // A complete noncanonical zero is an integer, but cannot name a document.
    assert_eq!(decode_uvarint_ascending(&[0xf8, 0]).unwrap().1, 0);
    assert_eq!(doc_short_id_len(&[0xf8, 0]), None);
    assert!(decode_doc_short_id_prefix(&[0xf8, 0]).is_err());
}
