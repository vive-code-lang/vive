#[allow(unused_mut)]
mod generated {
    include!("vive_unique_delete_generated.rs");
}

pub(super) fn evaluate(stored: &[u8], owner: &[u8]) -> (bool, u64) {
    generated::evaluate(stored, owner)
}
