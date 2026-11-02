use cid::{Cid, Error, Version, multihash::Multihash};
use std::io::{self, Read};

mod ffi { include!("ffi.rs"); }
use ffi::vive_cid_parse_result as Parsed;

/// Decode the first CID in a binary blockstore key, leaving any trailing bytes unread.
pub fn parse_cid(input: &[u8]) -> Result<Cid, Error> {
    let parsed = unsafe { ffi::vive_cid_parse(input.as_ptr(), input.len()) };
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
