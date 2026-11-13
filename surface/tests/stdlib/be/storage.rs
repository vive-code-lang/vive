pub fn encode_uvarint_ascending(mut buf: Vec<u8>, value: u64) -> Vec<u8> {
    let start = buf.len();
    let width = vive_key_width::evaluate(value).expect("unsigned storage width");
    buf.resize(start + width as usize, 0);
    let (tag, result) = vive_key_write::evaluate(&mut buf[start..], value)
        .expect("initialized destination of the selected width");
    assert_eq!((tag, result), (0, width), "storage field rejected its canonical width");
    buf
}
