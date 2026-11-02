use cid::{Cid, Error, Version, multihash::Multihash};
use std::io::{self, Read};

unsafe extern "C" {
    fn vive_cid_parse(
        input: *const u8,
        input_len: usize,
        status: *mut u64,
        version: *mut u64,
        codec: *mut u64,
        hash: *mut u64,
        digest_offset: *mut u64,
        digest_length: *mut u64,
        consumed: *mut u64,
    ) -> bool;
}

/// Decode the first CID in a binary blockstore key, leaving any trailing bytes unread.
pub fn parse_cid(input: &[u8]) -> Result<Cid, Error> {
    let (mut status, mut version, mut codec, mut hash) = (0, 0, 0, 0);
    let (mut offset, mut length, mut consumed) = (0, 0, 0);
    // SAFETY: Vive borrows the input and seven distinct output words for this call.
    let completed = unsafe {
        vive_cid_parse(
            input.as_ptr(),
            input.len(),
            &mut status,
            &mut version,
            &mut codec,
            &mut hash,
            &mut offset,
            &mut length,
            &mut consumed,
        )
    };
    assert!(completed, "a Rust slice and live result slots satisfy the checked CID ABI");
    match status {
        0 => {
            let digest = &input[offset as usize..][..length as usize];
            Cid::new(Version::try_from(version)?, codec, Multihash::wrap(hash, digest)?)
        }
        1 => Err(Error::Io(io::ErrorKind::UnexpectedEof.into())),
        2 => Err(Error::VarIntDecodeError),
        3 => Err(Error::InvalidCidVersion),
        4 => Err(Error::InvalidExplicitCidV0),
        5 => Err(Error::ParsingError),
        // read_exact's fixed-size EOF differs from the varint reader's EOF,
        // including in Debug. Get that standard error without decoding the CID again.
        6 => Err(Error::Io(io::empty().read_exact(&mut [0; 32]).unwrap_err())),
        _ => unreachable!("unknown checked CID parse status"),
    }
}
