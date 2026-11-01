use std::sync::Arc;

use db::DB;
use schema::{CollectionVersion, FieldDescription, FieldKind, QuerySource};
use storage::corekv::Key;
use storage::keys::{systemstore::CollectionID, ViewCacheKey};
use storage::RegolithStore;

#[test]
fn truncating_a_legacy_view_clears_its_stored_root() {
    workers::block_on(async {
        let store = Arc::new(RegolithStore::in_memory().unwrap());
        let db = DB::from_arc(store.clone()).unwrap();
        let mut view = CollectionVersion::new(
            "Target",
            "target-v1",
            "target-root",
            vec![FieldDescription::new("1", "_docID", FieldKind::doc_id())],
        );
        view.query = Some(QuerySource::new(serde_json::json!({})));
        view.is_materialized = true;
        db.create_collection(view).await.unwrap();

        // The stored zero root selects a different prefix from the legacy index fallback.
        let write = db.new_txn(false).await.unwrap();
        let mapping = CollectionID::new("target-root").bytes();
        write.systemstore().unwrap().set(&mapping, b"0").await.unwrap();
        write.commit().await.unwrap();
        drop(db);
        let db = DB::open_from_arc(store).await.unwrap();
        let view = db.get_collection("Target").unwrap().unwrap();
        let cached = ViewCacheKey::new(view.schema().root_id, 1).bytes();
        let other = ViewCacheKey::new(view.resolved_root_id(), 1).bytes();
        assert_ne!(cached, other);

        let write = db.new_txn(false).await.unwrap();
        {
            let data = write.datastore().unwrap();
            data.set(&cached, b"target").await.unwrap();
            data.set(&other, b"other").await.unwrap();
        }
        write.commit().await.unwrap();
        db.truncate_collection("Target", None).await.unwrap();

        let read = db.new_txn(true).await.unwrap();
        let data = read.datastore().unwrap();
        assert!(data.get(&cached).await.unwrap().is_none());
        assert_eq!(data.get(&other).await.unwrap().as_deref(), Some(&b"other"[..]));
    })
    .unwrap();
}
