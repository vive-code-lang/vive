use document::NormalValue;
use schema::{IndexDescription, IndexedFieldDescription};
use storage::backends::test_suite::on_workers;
use storage::corekv::{Error, Store};
use storage::index::{CollectionIndex, UniqueIndex};
use storage::keys::{datastore::IndexedField, doc_id_index::encode_doc_short_id, IndexDataStoreKey};
use storage::RegolithStore;

#[test]
fn unique_delete_preserves_other_owners_and_propagates_write_errors() {
    on_workers(|| async {
        let store = RegolithStore::in_memory().unwrap();
        let index = UniqueIndex::new(1, IndexDescription {
            id: 1, name: "owner".into(), unique: true, kind: None, auto_generated: false,
            fields: vec![IndexedFieldDescription { name: "name".into(), descending: false }],
        });
        let owner = u64::MAX;
        let exact = encode_doc_short_id(owner);
        for (name, stored, remove) in [
            ("absent", None, true),
            ("empty", Some(vec![]), true),
            ("owned", Some(exact), true),
            ("other", Some(encode_doc_short_id(owner - 1)), false),
            ("malformed", Some(vec![0xff]), false),
        ] {
            let value = NormalValue::String(name.into());
            let key = IndexDataStoreKey::new(1, 1, vec![IndexedField::new(value.clone(), false)])
                .try_bytes().unwrap();
            let values = [value];
            if let Some(bytes) = &stored {
                let mut write = store.new_txn(false).await.unwrap();
                write.set(&key, bytes).await.unwrap();
                write.commit().await.unwrap();
            }
            let mut read = store.new_txn(true).await.unwrap();
            let result = index.delete(&mut read, owner, &values).await;
            if remove {
                assert!(matches!(result, Err(Error::ReadOnlyTxn)), "{name}: {result:?}");
            } else {
                result.unwrap();
            }
            let mut write = store.new_txn(false).await.unwrap();
            index.delete(&mut write, owner, &values).await.unwrap();
            write.commit().await.unwrap();
            let after = store.new_txn(true).await.unwrap().get(&key).await.unwrap();
            assert_eq!(after.as_deref(), if remove { None } else { stored.as_deref() }, "{name}");
        }
        let values = [NormalValue::Null];
        let mut write = store.new_txn(false).await.unwrap();
        for id in [owner - 1, owner] {
            index.save(&mut write, id, &values).await.unwrap();
        }
        index.delete(&mut write, owner, &values).await.unwrap();
        write.commit().await.unwrap();
        let read = store.new_txn(true).await.unwrap();
        for id in [owner - 1, owner] {
            let key = IndexDataStoreKey::with_doc_short_id(
                1, 1, vec![IndexedField::new(NormalValue::Null, false)], id,
            ).try_bytes().unwrap();
            assert_eq!(read.has(&key).await.unwrap(), id != owner);
        }
    });
}
