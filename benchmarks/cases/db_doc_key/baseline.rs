// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;

#[no_mangle]
pub unsafe extern "C" fn rust_db_doc_key(out: *mut u8, cap: usize, id: u64, alias: u64, used: *mut u64) -> bool {
    if !byte_abi::with_result(out,cap,used) || alias > 1 { return false }
    let mut key = [0u8;15];
    key[..4].copy_from_slice(if alias == 0 { b"/d/s" } else { b"/d/r" });
    let mut len = 4;
    if id != 0 {
        key[4] = b'/';
        len = match id {
            1..=239 => { key[5] = id as u8; 6 }
            240..=2287 => {
                let payload = id-240;
                key[5] = 240+(payload >> 8) as u8;
                key[6] = payload as u8;
                7
            }
            _ => {
                let bytes = id.to_be_bytes();
                let first = (id.leading_zeros()/8) as usize;
                key[5] = (255-first) as u8;
                key[6..14-first].copy_from_slice(&bytes[first..]);
                14-first
            }
        };
    }
    if alias != 0 { key[len] = b'/'; len += 1 }
    if len > cap { return false }
    std::ptr::copy_nonoverlapping(key.as_ptr(),out,len);
    *used = len as u64;
    true
}
