use crate::{collection::Collection, docid::map, error::Error};
use datastore::NamespaceView;
use query::error::{QueryError, Result};

#[allow(unused_mut)]
mod generated {
    include!("vive_create_admission_generated.rs");
}

struct Host;
impl generated::Host for Host {}

enum Stage {
    ShortId,
    PublicId,
    DeletedMarker,
}

enum Action {
    ReadPublic,
    ReadMarker,
    Register,
    Duplicate,
    Deleted,
}

fn decide(stage: Stage, found: bool) -> Action {
    match generated::evaluate::<Host>(stage as u64, found) {
        (true, 0) => Action::ReadPublic,
        (true, 1) => Action::ReadMarker,
        (true, 2) => Action::Register,
        (true, 3) => Action::Duplicate,
        (true, 4) => Action::Deleted,
        _ => unreachable!("unknown document creation action"),
    }
}

pub(super) async fn check(
    systemstore: &NamespaceView,
    datastore: &NamespaceView,
    collection: &Collection,
    short_id: u64,
    public_id: &str,
) -> Result<()> {
    let execution = |error: Error| QueryError::execution(error.to_string());
    let occupied = map::get_doc_id(systemstore, short_id)
        .await
        .map_err(execution)?;
    let mut action = decide(Stage::ShortId, occupied.is_some());
    let mut reference = None;
    loop {
        action = match action {
            Action::ReadPublic => {
                reference = map::get_doc_ref(systemstore, public_id)
                    .await
                    .map_err(execution)?;
                decide(Stage::PublicId, reference.is_some())
            }
            Action::ReadMarker => {
                let held = reference.expect("the deleted marker belongs to a found reference");
                let deleted = collection.is_deleted(datastore, held.doc_short_id)
                    .await
                    .map_err(execution)?;
                decide(Stage::DeletedMarker, deleted)
            }
            Action::Register => return Ok(()),
            Action::Duplicate => {
                let id = occupied.as_deref().unwrap_or(public_id);
                return Err(QueryError::execution(format!(
                    "Document with ID {id} already exists"
                )));
            }
            Action::Deleted => return Err(QueryError::execution(format!(
                "a document with the given ID has been deleted. DocID: {public_id}"
            ))),
        };
    }
}
