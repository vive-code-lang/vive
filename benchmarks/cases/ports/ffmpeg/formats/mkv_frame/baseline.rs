include!("views.rs");
extern "C" {
    fn vmkf_share(block: u64, result: *mut u64) -> bool;
    fn vmkf_adopt(data: u64, size: u64, result: *mut u64) -> bool;
    fn vmkf_free(data: u64) -> bool;
}

#[no_mangle]
pub unsafe extern "C" fn rust_mkv_frame(block: u64, data: u64, size: u64, padding: u64,
                                        emit: u64, result: *mut u64) -> bool {
    if !admit([out(result)]) { return false; }
    if emit == 0 {
        if block == 0 { vmkf_free(data); }
        result.write(0);
        return true;
    }
    let mut owned = 0;
    if block != 0 {
        if !vmkf_share(block, &mut owned) { return false; }
    } else if !vmkf_adopt(data, size.wrapping_add(padding), &mut owned) {
        vmkf_free(data);
        return false;
    }
    result.write(owned);
    true
}
