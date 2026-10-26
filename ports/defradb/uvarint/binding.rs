#[allow(unused_mut)]
mod encode {
    include!("vive_uvarint_encode.rs");
}

#[allow(unused_mut)]
mod read {
    include!("vive_uvarint_read.rs");
}

struct KeyBytes;

impl encode::Host for KeyBytes {}

impl read::Host for KeyBytes {
    type Byte = u8;

    fn byte_value(byte: &u8) -> u64 {
        u64::from(*byte)
    }
}

pub fn encode_uvarint_ascending(mut buf: Vec<u8>, value: u64) -> Vec<u8> {
    let (_, prefix, payload, width) = encode::evaluate::<KeyBytes>(value);
    buf.push(prefix as u8);
    let bytes = payload.to_be_bytes();
    buf.extend_from_slice(&bytes[bytes.len() - width as usize..]);
    buf
}

pub(crate) fn read_uvarint(buf: &[u8]) -> Option<(usize, u64)> {
    let (complete, width, value) = read::evaluate::<KeyBytes>(buf);
    complete.then_some((width as usize, value))
}
