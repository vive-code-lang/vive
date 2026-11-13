pub fn encode_uvarint_ascending(mut buf: Vec<u8>, value: u64) -> Vec<u8> {
    let prefix = buf.len();
    let width = vive_key_width::evaluate(value).expect("u64 has a canonical key width");
    buf.resize(prefix + width as usize, 0);
    vive_key_write::evaluate(&mut buf[prefix..], value).expect("complete key destination");
    buf
}
