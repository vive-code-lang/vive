// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//! Encode an unsigned delete composite and its content address.

use crate::cid_encoding::push_cid_bytes;
use cid::Cid;

unsafe extern "C" {
    fn vive_document_delete(
        version: *const u8, version_len: usize,
        heads: *const u8, heads_len: usize, max_priority: u64,
        parent: *mut u8, parent_cap: usize, work: *mut u8, work_cap: usize,
        frame: *mut u8, frame_cap: usize, written: *mut u64,
    ) -> bool;
}

/// The caller uses the standard encoder when the checked constructor declines.
pub fn encode(version: &str, heads: &[Cid], max_priority: u64) -> Option<(Vec<u8>, Cid)> {
    if heads.len() > 2 || heads.iter().any(|cid| cid.encoded_len() != 36) {
        return None;
    }
    let mut previous = Vec::with_capacity(heads.len() * 36);
    for cid in heads {
        push_cid_bytes(&mut previous, cid);
    }
    let mut bytes = vec![0; 256 + version.len() + previous.len()];
    let mut work = [0; 136];
    let mut frame = [0; 36];
    let mut written = 0;
    // SAFETY: all byte regions and the result word are live and disjoint during this call.
    let accepted = unsafe {
        vive_document_delete(
            version.as_ptr(), version.len(), previous.as_ptr(), previous.len(), max_priority,
            bytes.as_mut_ptr(), bytes.len(), work.as_mut_ptr(), work.len(),
            frame.as_mut_ptr(), frame.len(), &mut written,
        )
    };
    if !accepted {
        return None;
    }
    bytes.truncate(written as usize);
    Some((bytes, Cid::try_from(&frame[..]).ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::block::{generate_cid_from_bytes, Block, CompositeDeltaPayload, CrdtDelta};

    #[test]
    fn encodes_the_original_tombstone_and_defers_other_head_shapes() {
        let a: Cid = "bafyreietd4zrpryoigrbboqsdlca22rbu2pxgpqpjoxd4nsvlc6gs5guxa".parse().unwrap();
        let b: Cid = "bafyreie7p327rphbfjbdtcjydfnh5ej5sizgqwp24wcqdmammuv2tkwfnm".parse().unwrap();
        for heads in [vec![], vec![a], vec![a, b], vec![b, a]] {
            let block = Block::new(CrdtDelta::Composite(CompositeDeltaPayload {
                schema_version_id: "v1".into(), priority: 4, status: 2,
            }), heads.clone(), vec![]);
            let bytes = block.to_dag_cbor().unwrap();
            let cid = generate_cid_from_bytes(&bytes).unwrap();
            assert_eq!(encode("v1", &heads, 3), Some((bytes, cid)));
        }
        assert!(encode("v1", &[a, b, a], 3).is_none());
        assert!(encode("v1", &[Cid::new_v1(0x55, *a.hash())], 3).is_none());
    }
}
