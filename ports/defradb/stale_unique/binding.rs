use super::IndexType;
use storage::index::UniqueIndex;
use datastore::NamespaceView;
use storage::corekv::Error;

#[allow(unused_mut)]
mod generated {
    include!("vive_stale_unique_generated.rs");
}

struct Host;
impl generated::Host for Host {}

enum Stage {
    Index,
    Holder,
    Body,
    Marker,
}

#[derive(PartialEq)]
enum Action {
    ReadHolder,
    ReadBody,
    ReadMarker,
    SaveSame,
    Reclaim,
    Refuse,
}

fn decide(stage: Stage, present: bool, left: u64, right: u64) -> Action {
    match generated::evaluate::<Host>(stage as u64, present, left, right) {
        (true, 0) => Action::ReadHolder,
        (true, 1) => Action::ReadBody,
        (true, 2) => Action::ReadMarker,
        (true, 3) => Action::SaveSame,
        (true, 4) => Action::Reclaim,
        (true, 5) => Action::Refuse,
        _ => unreachable!("unknown stale unique action"),
    }
}

pub(super) async fn select<'a>(
    datastore: &NamespaceView,
    index: &'a IndexType,
    collection_id: &str,
    incoming: u64,
    values: &[document::NormalValue],
) -> Result<(&'a UniqueIndex, Option<u64>), Error> {
    let unique = match index {
        IndexType::Unique(unique) => Some(unique),
        _ => None,
    };
    let mut holder = None;
    let mut action = decide(Stage::Index, unique.is_some(), collection_id.len() as u64, 0);
    loop {
        action = match action {
            Action::ReadHolder => {
                holder = unique.expect("only unique indexes have holders")
                    .conflicting_doc_id(datastore, values).await?;
                decide(Stage::Holder, holder.is_some(), holder.unwrap_or_default(), incoming)
            }
            Action::ReadBody => {
                let key = storage::keys::doc_key(collection_id, holder.expect("selected holder"));
                decide(Stage::Body, datastore.has(&key).await?, 0, 0)
            }
            Action::ReadMarker => {
                let held = holder.expect("selected holder");
                let key = storage::keys::deleted_doc_key(collection_id, held);
                decide(Stage::Marker, datastore.has(&key).await?, 0, 0)
            }
            Action::SaveSame | Action::Reclaim => {
                let displaced = if action == Action::Reclaim { holder } else { None };
                return Ok((unique.expect("only unique indexes have holders"), displaced));
            }
            Action::Refuse => return Err(Error::UniqueConstraintViolation),
        };
    }
}
