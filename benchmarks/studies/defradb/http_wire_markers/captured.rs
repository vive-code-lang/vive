use std::slice;

fn split_line(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = input.windows(2).position(|part| part == b"\r\n")?;
    Some((&input[..end], &input[end + 2..]))
}

fn parse(wire: &[u8], expected: Option<&[u8]>) -> Option<[u64; 10]> {
    let (line, mut headers) = split_line(wire)?;
    let (method, path) = if let Some(path) = line.strip_prefix(b"PATCH ") {
        (3, path)
    } else {
        (4, line.strip_prefix(b"DELETE ")?)
    };
    let name_and_id = path.strip_prefix(b"/api/v0/collections/")?;
    let name_at = line.len() - name_and_id.len();
    let slash = name_and_id.iter().position(|&byte| byte == b'/')?;
    let name = &name_and_id[..slash];
    if name.is_empty() || expected.is_some_and(|value| value != name) { return None; }
    let id_and_version = name_and_id[slash..].strip_prefix(b"/document/")?;
    let id = id_and_version.strip_suffix(b" HTTP/1.1")?;
    if id.is_empty() || id.contains(&b' ') { return None; }
    let mut length = None;
    loop {
        let (field, rest) = split_line(headers)?;
        headers = rest;
        if field.is_empty() { break; }
        if let Some(value) = field.strip_prefix(b"content-length: ") {
            if length.is_some() || value.is_empty() || !value.iter().all(u8::is_ascii_digit) {
                return None;
            }
            length = Some(std::str::from_utf8(value).ok()?.parse::<usize>().ok()?);
        } else if !field.contains(&b':') { return None; }
    }
    if length.unwrap_or(0) != headers.len() || (method == 3 && length.is_none()) { return None; }
    Some([method, (line.len() - id_and_version.len()) as u64, id.len() as u64,
          (wire.len() - headers.len()) as u64, headers.len() as u64, 0, 0, 0,
          name_at as u64, name.len() as u64])
}

#[no_mangle]
pub unsafe extern "C" fn vive_natural_http_request(
    wire: *const u8, length: usize,
    collection: *const u8, collection_length: usize,
    method: *mut u64,
    id_at: *mut u64,
    id_len: *mut u64,
    body_at: *mut u64,
    body_len: *mut u64,
) -> bool {
    let Some(fields) = parse(slice::from_raw_parts(wire, length), Some(slice::from_raw_parts(collection, collection_length))) else {
        return false;
    };
    *method = fields[0];
    *id_at = fields[1];
    *id_len = fields[2];
    *body_at = fields[3];
    *body_len = fields[4];
    true
}

#[no_mangle]
pub unsafe extern "C" fn vive_natural_http_stock_request(
    wire: *const u8, length: usize,
    collection: *const u8, collection_length: usize,
    method: *mut u64,
    id_at: *mut u64,
    id_len: *mut u64,
    body_at: *mut u64,
    body_len: *mut u64,
    show_deleted: *mut u64,
    selector_at: *mut u64,
    selector_len: *mut u64,
) -> bool {
    let Some(fields) = parse(slice::from_raw_parts(wire, length), Some(slice::from_raw_parts(collection, collection_length))) else {
        return false;
    };
    *method = fields[0];
    *id_at = fields[1];
    *id_len = fields[2];
    *body_at = fields[3];
    *body_len = fields[4];
    *show_deleted = fields[5];
    *selector_at = fields[6];
    *selector_len = fields[7];
    true
}

#[no_mangle]
pub unsafe extern "C" fn vive_natural_http_dynamic_request(
    wire: *const u8, length: usize,
    method: *mut u64,
    id_at: *mut u64,
    id_len: *mut u64,
    body_at: *mut u64,
    body_len: *mut u64,
    show_deleted: *mut u64,
    selector_at: *mut u64,
    selector_len: *mut u64,
    name_at: *mut u64,
    name_len: *mut u64,
) -> bool {
    let Some(fields) = parse(slice::from_raw_parts(wire, length), None) else {
        return false;
    };
    *method = fields[0];
    *id_at = fields[1];
    *id_len = fields[2];
    *body_at = fields[3];
    *body_len = fields[4];
    *show_deleted = fields[5];
    *selector_at = fields[6];
    *selector_len = fields[7];
    *name_at = fields[8];
    *name_len = fields[9];
    true
}
