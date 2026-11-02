use document::DocID;
use std::{slice, str};

#[no_mangle]
pub unsafe extern "C" fn benchmark_seed(data: *const u8, size: usize, output: *mut u8) -> bool {
    let Ok(name) = str::from_utf8(slice::from_raw_parts(data, size)) else { return false };
    let id = DocID::new_v0_from_seed(name);
    slice::from_raw_parts_mut(output, 16).copy_from_slice(id.uuid().as_bytes());
    true
}

#[no_mangle]
pub unsafe extern "C" fn benchmark_whole(data: *const u8, size: usize, output: *mut u8) -> bool {
    let Ok(cid) = cid::Cid::try_from(slice::from_raw_parts(data, size)) else { return false };
    let id = DocID::new_v0(cid);
    let out = slice::from_raw_parts_mut(output, 54);
    out[..2].copy_from_slice(&id.version().to_be_bytes());
    out[2..18].copy_from_slice(id.uuid().as_bytes());
    id.cid().unwrap().write_bytes(&mut out[18..]).ok() == Some(36)
}

#[no_mangle]
pub unsafe extern "C" fn benchmark_text(
    data: *const u8, size: usize, output: *mut u8, cap: usize, written: *mut usize,
) -> bool {
    let Ok(cid) = cid::Cid::try_from(slice::from_raw_parts(data, size)) else { return false };
    #[cfg(inline_cid)]
    let text = defra_core::cid_encoding::CidText::new(&cid);
    #[cfg(not(inline_cid))]
    let text = cid.to_string();
    let bytes = text.as_str().as_bytes();
    if bytes.len() > cap { return false; }
    slice::from_raw_parts_mut(output, cap)[..bytes.len()].copy_from_slice(bytes);
    *written = bytes.len();
    true
}
