use std::sync::Arc;

use db::block::heads::document;
use db::DB;
use defra_core::block::generate_cid_from_bytes;
use storage::corekv::Key;
use storage::keys::headstore::HeadstoreDocKey;
use storage::RegolithStore;

#[test]
fn reopening_promotes_a_partially_encoded_legacy_head() {
    workers::block_on(async {
        let store = Arc::new(RegolithStore::in_memory().unwrap());
        let cid = generate_cid_from_bytes(b"field head").unwrap();
        let key = HeadstoreDocKey::new(47, "name", cid);
        {
            let db = DB::from_arc(store.clone()).unwrap();
            let txn = db.new_txn(false).await.unwrap();
            txn.headstore().unwrap().set(&key.bytes(), &[0x81]).await.unwrap();
            txn.commit().await.unwrap();
        }

        let db = DB::open_from_arc(store).await.unwrap();
        let txn = db.new_txn(true).await.unwrap();
        let heads = txn.headstore().unwrap();
        assert!(heads.get(&key.bytes()).await.unwrap().is_none());
        let set = document::load(&heads, 47).await.unwrap();
        let name = document::name("name", &cid);
        assert_eq!(set.live().find(|(field, _)| field == &name).unwrap().1, 1);
    })
    .unwrap();
}
