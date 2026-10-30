use cid::{Cid, Error, Version, multihash::Multihash};
use std::io::{self, Read};

#[repr(C)]
struct Parsed {
    ok: bool,
    out_status: u64,
    out_version: u64,
    out_codec: u64,
    out_hash: u64,
    out_offset: u64,
    out_length: u64,
    out_consumed: u64,
}

unsafe extern "C" {
    fn vive_cid_parse(input: *const u8, input_len: usize) -> Parsed;
}

/// Decode the first CID in a binary blockstore key, leaving any trailing bytes unread.
pub fn parse_cid(input: &[u8]) -> Result<Cid, Error> {
    // SAFETY: the checked export borrows the slice for this call.
    let parsed = unsafe { vive_cid_parse(input.as_ptr(), input.len()) };
    assert!(parsed.ok, "a Rust slice satisfies the checked CID ABI");
    let Parsed { out_status: status, out_version: version, out_codec: codec, out_hash: hash,
        out_offset: offset, out_length: length, .. } = parsed;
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
