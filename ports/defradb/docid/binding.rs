use super::{DocIdFormatError, DOC_ID_V0};

#[allow(unused_mut)]
mod split {
    include!("vive_doc_id_split.rs");
}

#[allow(unused_mut)]
mod version {
    include!("vive_doc_id_version.rs");
}

pub(super) fn split_text(text: &str) -> Result<(&str, &str), DocIdFormatError> {
    let (found, offset) = split::evaluate(text.as_bytes());
    if !found {
        return Err(DocIdFormatError::Malformed);
    }
    let offset = offset as usize;
    Ok((&text[..offset], &text[offset + 1..]))
}

pub(super) fn version_frame(bytes: &[u8], binary: bool) -> Result<(u16, usize), DocIdFormatError> {
    let (ok, version, uuid_start, unsupported) =
        version::evaluate(bytes, binary, u64::from(DOC_ID_V0));
    if ok {
        Ok((version as u16, uuid_start as usize))
    } else if unsupported {
        Err(DocIdFormatError::InvalidVersion(version as u16))
    } else {
        Err(DocIdFormatError::Malformed)
    }
}
