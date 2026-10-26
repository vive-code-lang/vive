#[allow(unused_mut)]
mod generated {
    include!("vive_like_generated.rs");
}

struct Bytes;

impl generated::Host for Bytes {
    type Byte = u8;

    fn byte_value(byte: &u8) -> u64 {
        u64::from(*byte)
    }
}

pub fn like_pattern_match(text: &str, pattern: &str) -> bool {
    // The Vive procedure returns ok for both a match and a mismatch.
    generated::evaluate::<Bytes>(text.as_bytes(), pattern.as_bytes()).1
}
