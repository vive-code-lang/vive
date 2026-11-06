#[allow(unused_mut)]
mod generated {
    include!("vive_head_priority_generated.rs");
}

pub fn decode_priority_varint(buf: &[u8]) -> u64 {
    generated::evaluate(buf).1
}
