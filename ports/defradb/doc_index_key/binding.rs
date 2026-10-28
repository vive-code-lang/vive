unsafe extern "C" {
    fn vive_doc_index_key(dst: *mut u8, len: usize, id: u64, alias: u64, used: *mut u64) -> bool;
}

pub(super) fn key(id: u64, alias: bool) -> Vec<u8> {
    // "/d/r/", a nine-byte short ID, and the optional trailing slash.
    let mut bytes = [0u8; 15];
    let mut used = 0;
    let ok = unsafe {
        vive_doc_index_key(bytes.as_mut_ptr(), bytes.len(), id, u64::from(alias), &mut used)
    };
    assert!(ok, "document-index key fits its fixed buffer");
    bytes[..used as usize].to_vec()
}
