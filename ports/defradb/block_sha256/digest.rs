use defra_core::{block::generate_cid_from_bytes, Block};

#[test]
fn hashes_the_canonical_parent_block() {
    let bytes = include_bytes!("data/vive_block_sha256_parent.cbor");
    let decoded = Block::from_dag_cbor(bytes).unwrap();
    let mut heads = decoded.heads.unwrap();
    let mut links = decoded.links.unwrap();
    heads.reverse();
    links.reverse();
    let block = Block::new(decoded.delta, heads, links);
    assert_eq!(block.to_dag_cbor().unwrap().as_slice(), bytes);

    let cid = block.generate_cid().unwrap();
    assert_eq!(
        cid.to_string(),
        "bafyreif4yfkwyuo56dpvnp22y2sx73yrkih2pczacbkbqm6hkchkzaklxq"
    );
    assert_eq!(generate_cid_from_bytes(bytes).unwrap(), cid);
}
