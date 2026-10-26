#[allow(unused_mut)]
mod generated {
    include!("vive_head_priority_generated.rs");
}

struct HeadBytes;

impl generated::Host for HeadBytes {
    type Byte = u8;

    fn byte_value(byte: &u8) -> u64 {
        u64::from(*byte)
    }
}

pub fn decode_priority_varint(buf: &[u8]) -> u64 {
    generated::evaluate::<HeadBytes>(buf).1
}
