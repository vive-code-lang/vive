use cid::Cid;
use defra_core::{Block, CrdtDelta, DAGLink, LwwDeltaPayload};

#[test]
fn orders_heads_and_links_by_canonical_cid_text() {
    // SHA-256 raw blocks containing "raw order child 01" and "raw order child 51".
    let low: Cid = "bafkreihmvqrtngewv3ifc3cpg7zwyrwgjxb2eojh65uaijzekjkoghdtka"
        .parse()
        .unwrap();
    let high: Cid = "bafkreih4da5mnwmbbs2wmmj4ib2x4zmcnx2ou6mufvia7wkgmevrroiz54"
        .parse()
        .unwrap();
    assert!(low.to_bytes() < high.to_bytes());
    let block = Block::new(
        CrdtDelta::Lww(LwwDeltaPayload {
            field_name: "name".into(),
            priority: 1,
            schema_version_id: "schema1".into(),
            data: b"value".to_vec(),
        }),
        vec![low, high],
        vec![DAGLink::new("z", low), DAGLink::new("a", high)],
    );
    assert_eq!(block.heads.as_deref(), Some(&[high, low][..]));
    let links = block.links.unwrap();
    assert_eq!([links[0].link, links[1].link], [high, low]);
}
