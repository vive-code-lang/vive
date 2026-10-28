// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//! Priority and prior heads needed to rebuild the commit-height index.

use crate::block::Block;
use cid::Cid;

unsafe extern "C" {
    fn vive_lww_history(
        input: *const u8,
        len: usize,
        priority: *mut u64,
        head_start: *mut u64,
        head_length: *mut u64,
    ) -> bool;
}

fn lww_lineage(bytes: &[u8]) -> Option<(u64, Vec<Cid>)> {
    let (mut priority, mut start, mut length) = (0, 0, 0);
    // SAFETY: the checked reader borrows the slice and three distinct output words for this call.
    let recognized = unsafe {
        vive_lww_history(bytes.as_ptr(), bytes.len(), &mut priority, &mut start, &mut length)
    };
    if !recognized {
        return None;
    }
    let heads = if length == 0 {
        Vec::new()
    } else {
        let frame = &bytes[start as usize..][..length as usize];
        vec![Cid::try_from(frame).ok()?]
    };
    Some((priority, heads))
}

/// Recognize canonical unsigned LWW fields, then defer every other wire shape
/// and decoding error to the standard block decoder.
pub fn decode(bytes: &[u8]) -> Option<(u64, Vec<Cid>)> {
    lww_lineage(bytes).or_else(|| {
        let block = Block::from_dag_cbor(bytes).ok()?;
        Some((block.delta.priority(), block.heads.unwrap_or_default()))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::block::{CrdtDelta, LwwDeltaPayload};

    #[test]
    fn reads_linear_lww_and_preserves_typed_fallback() {
        let field = |priority, heads| Block::new(CrdtDelta::Lww(LwwDeltaPayload {
            field_name: "age".into(),
            priority,
            schema_version_id: "v1".into(),
            data: vec![0xff],
        }), heads, vec![]);
        let genesis = field(1, vec![]);
        let parent = genesis.generate_cid().unwrap();
        assert_eq!(lww_lineage(&genesis.to_dag_cbor().unwrap()), Some((1, vec![])));
        let bytes = field(2, vec![parent]).to_dag_cbor().unwrap();
        assert_eq!(lww_lineage(&bytes), Some((2, vec![parent])));

        // The standard decoder also accepts a nonpreferred two-byte priority.
        let label = b"\x68priority";
        let at = bytes.windows(label.len()).position(|s| s == label).unwrap() + label.len();
        let mut wide = bytes.clone();
        wide.splice(at..=at, [0x18, 2]);
        assert!(lww_lineage(&wide).is_none());
        assert_eq!(decode(&wide), Some((2, vec![parent])));
        wide.pop();
        assert!(decode(&wide).is_none());
    }
}
