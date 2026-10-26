use super::{encode_doc_short_id, MaybeSend, NormalValue, Reader, Result, UniqueIndex, Writer};

#[allow(unused_mut)]
mod generated {
    include!("vive_unique_delete_generated.rs");
}

struct Bytes;

impl generated::Host for Bytes {
    type Byte = u8;

    fn byte_value(byte: &u8) -> u64 {
        u64::from(*byte)
    }
}

#[derive(PartialEq)]
enum Action {
    ReadOwner,
    Remove,
    Keep,
}

fn decide(observed: bool, has_nil: bool, stored: &[u8], owner: &[u8]) -> Action {
    match generated::evaluate::<Bytes>(observed, has_nil, stored, owner) {
        (true, 0) => Action::ReadOwner,
        (true, 1) => Action::Remove,
        (true, 2) => Action::Keep,
        _ => unreachable!("invalid unique index deletion action"),
    }
}

pub(super) async fn delete<T: Reader + Writer + MaybeSend>(
    index: &UniqueIndex,
    txn: &mut T,
    doc_short_id: u64,
    values: &[NormalValue],
) -> Result<()> {
    let key = match decide(false, UniqueIndex::has_nil_field(values), &[], &[]) {
        Action::Remove => index.build_key_with_doc_short_id(values, doc_short_id)?,
        Action::ReadOwner => {
            let key = index.build_key(values)?;
            let stored = txn.get(&key).await?.unwrap_or_default();
            let owner = if stored.is_empty() {
                Vec::new()
            } else {
                encode_doc_short_id(doc_short_id)
            };
            if decide(true, false, &stored, &owner) == Action::Keep {
                return Ok(());
            }
            key
        }
        Action::Keep => unreachable!("a shared slot has not been read yet"),
    };
    txn.delete(&key).await
}
