use super::{encode_doc_short_id, MaybeSend, NormalValue, Reader, Result, UniqueIndex, Writer};

#[path = "vive_unique_delete_policy.rs"]
mod policy;

fn same_owner(stored: &[u8], owner: &[u8]) -> bool {
    match policy::evaluate(stored, owner) {
        (true, 0) => false,
        (true, 1) => true,
        _ => unreachable!("invalid unique index owner comparison"),
    }
}

pub(super) async fn delete<T: Reader + Writer + MaybeSend>(
    index: &UniqueIndex,
    txn: &mut T,
    doc_short_id: u64,
    values: &[NormalValue],
) -> Result<()> {
    let key = if UniqueIndex::has_nil_field(values) {
        index.build_key_with_doc_short_id(values, doc_short_id)?
    } else {
        let key = index.build_key(values)?;
        if let Some(stored) = txn.get(&key).await? {
            if !stored.is_empty() && !same_owner(&stored, &encode_doc_short_id(doc_short_id)) {
                return Ok(());
            }
        }
        key
    };
    txn.delete(&key).await
}
