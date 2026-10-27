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

pub(super) fn evaluate(observed: bool, has_nil: bool, stored: &[u8], owner: &[u8]) -> (bool, u64) {
    generated::evaluate::<Bytes>(observed, has_nil, stored, owner)
}
