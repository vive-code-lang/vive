use super::UpsertInput;
use crate::error::{QueryError, Result};

#[allow(unused_mut)]
mod generated {
    include!("vive_upsert_generated.rs");
}

struct Host;
impl generated::Host for Host {}

pub(super) enum Action {
    Create(UpsertInput),
    Update(String, UpsertInput),
}

pub(super) fn select(
    ids: &[String],
    create: Option<&UpsertInput>,
    update: Option<&UpsertInput>,
) -> Result<Option<Action>> {
    match generated::evaluate::<Host>(ids.len() as u64, create.is_some(), update.is_some()) {
        (true, 0) => Ok(None),
        (true, 1) => Ok(Some(Action::Create(create.unwrap().clone()))),
        (true, 2) => Ok(Some(Action::Update(ids[0].clone(), update.unwrap().clone()))),
        (true, 3) => Err(QueryError::execution(
            "upsert filter matched no documents but no 'create' input was provided",
        )),
        (true, 4) => Err(QueryError::execution(
            "upsert matched existing document but no 'update' input was provided",
        )),
        (true, 5) => Err(QueryError::execution("cannot upsert multiple matching documents")),
        _ => unreachable!("unknown upsert action"),
    }
}
