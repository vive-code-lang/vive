use async_trait::async_trait;
use bytes::Bytes;
use crdt::traits::{Context, MergeResult, PriorityReader, ReplicatedData};
use crdt::{Lww, LwwDelta};
use defra_core::{types::DocId, Error};
use std::sync::Mutex;
use storage::corekv::{self, IterOptions, Iterator, Key, Reader, Store, Txn, Writer};
use storage::{keys::CRDTValueKey, RegolithStore};

fn context(is_create: bool) -> Context {
    Context {
        doc_id: DocId::new_unchecked("doc"),
        schema_version: "v1".into(),
        is_create,
    }
}

fn delta(priority: u64, data: &[u8]) -> LwwDelta {
    LwwDelta::new(b"doc".to_vec(), "field".into(), priority, "v1".into(), data.to_vec()).unwrap()
}

#[test]
fn committed_prefix_ties_tombstone_and_resurrection() {
    workers::block_on(async {
        let store = RegolithStore::in_memory().unwrap();
        let lww = Lww::new("v1", b"doc", "field").unwrap();
        let key = CRDTValueKey::new("v1", b"doc".to_vec(), "field");
        let p = 1 << 63;
        use MergeResult::{Applied, RejectedLowerPriority, RejectedTieBreak};
        for (priority, data, result, winner, winning_priority) in [
            (0, &[][..], RejectedTieBreak, &[][..], 0),
            (0, &[0], Applied, &[0], 0),
            (p, &[0x80], Applied, &[0x80], p),
            (p, &[0x7f, 0xff], RejectedTieBreak, &[0x80], p),
            (p, &[0x80, 0], Applied, &[0x80, 0], p),
            (p, &[0x80], RejectedTieBreak, &[0x80, 0], p),
            (p, &[0x80, 0], RejectedTieBreak, &[0x80, 0], p),
            (u64::MAX, &[], Applied, &[], u64::MAX),
            (p, &[0xff], RejectedLowerPriority { current: u64::MAX, incoming: p }, &[], u64::MAX),
            (u64::MAX, &[], RejectedTieBreak, &[], u64::MAX),
            (u64::MAX, &[0], Applied, &[0], u64::MAX),
        ] {
            let mut txn = store.new_txn(false).await.unwrap();
            let observed = lww.merge(&mut *txn, &context(false), &delta(priority, data)).await.unwrap();
            assert_eq!(observed, result);
            txn.commit().await.unwrap();
            let snapshot = store.new_txn(true).await.unwrap();
            assert_eq!(lww.value_or_tombstone(&*snapshot).await.unwrap().as_ref(), winner);
            assert_eq!(lww.priority(&*snapshot).await.unwrap(), winning_priority);
            if priority == 0 {
                // The read API treats a missing priority as zero. The first
                // rejection leaves both keys absent; the winner writes both.
                assert_eq!(snapshot.has(&key.bytes()).await.unwrap(), result.was_applied());
                assert_eq!(snapshot.has(&key.priority_key().bytes()).await.unwrap(), result.was_applied());
            }
        }
    }).unwrap();
}

#[test]
fn byte_and_priority_order_against_rust_slices() {
    workers::block_on(async {
        let bytes = [0, 0x7f, 0x80, 0xff];
        let mut values = vec![Vec::new()];
        for a in bytes {
            values.push(vec![a]);
            values.extend(bytes.map(|b| vec![a, b]));
        }
        let store = RegolithStore::in_memory().unwrap();
        let lww = Lww::new("v1", b"doc", "field").unwrap();
        let p = 1 << 63;
        let mut txn = store.new_txn(false).await.unwrap();
        for current in &values {
            for incoming in &values {
                for q in [p - 1, p, u64::MAX] {
                    lww.merge(&mut *txn, &context(true), &delta(p, current)).await.unwrap();
                    let result = lww.merge(&mut *txn, &context(false), &delta(q, incoming)).await.unwrap();
                    let expected = if q < p {
                        MergeResult::RejectedLowerPriority { current: p, incoming: q }
                    } else if q == p && incoming <= current {
                        MergeResult::RejectedTieBreak
                    } else {
                        MergeResult::Applied
                    };
                    assert_eq!(result, expected, "current={current:?} incoming={incoming:?} priority={q}");
                    let (winner, priority) = if expected.was_applied() {
                        (incoming, q)
                    } else {
                        (current, p)
                    };
                    assert_eq!(lww.value_or_tombstone(&*txn).await.unwrap().as_ref(), winner.as_slice());
                    assert_eq!(lww.priority(&*txn).await.unwrap(), priority);
                }
            }
        }
    }).unwrap();
}

// Delegate to a real transaction, recording or refusing each attempted
// operation before it reaches storage.
struct Trace<'a> {
    txn: &'a dyn Txn,
    calls: Mutex<Vec<(&'static str, Vec<u8>)>>,
    fail_at: Option<usize>,
}

impl Trace<'_> {
    fn record(&self, verb: &'static str, key: &[u8]) -> corekv::Result<()> {
        let mut calls = self.calls.lock().unwrap();
        calls.push((verb, key.into()));
        if self.fail_at == Some(calls.len() - 1) {
            return Err(corekv::Error::Other("injected register I/O failure".into()));
        }
        Ok(())
    }
}

impl corekv::private::Sealed for Trace<'_> {}
#[cfg_attr(not(target_arch = "wasm32"), async_trait)]
#[cfg_attr(target_arch = "wasm32", async_trait(?Send))]
impl Reader for Trace<'_> {
    async fn get(&self, key: &[u8]) -> corekv::Result<Option<Bytes>> {
        self.record("get", key)?;
        self.txn.get(key).await
    }
    async fn has(&self, key: &[u8]) -> corekv::Result<bool> {
        self.txn.has(key).await
    }
    async fn get_size(&self, key: &[u8]) -> corekv::Result<Option<usize>> {
        self.txn.get_size(key).await
    }
    async fn iterator(&self, opts: IterOptions) -> corekv::Result<Box<dyn Iterator>> {
        self.txn.iterator(opts).await
    }
}

#[cfg_attr(not(target_arch = "wasm32"), async_trait)]
#[cfg_attr(target_arch = "wasm32", async_trait(?Send))]
impl Writer for Trace<'_> {
    async fn set_shared(&self, key: &[u8], value: &[u8]) -> corekv::Result<()> {
        self.record("set", key)?;
        self.txn.set_shared(key, value).await
    }
    async fn delete_shared(&self, key: &[u8]) -> corekv::Result<()> {
        self.record("delete", key)?;
        self.txn.delete_shared(key).await
    }
}

#[test]
fn lazy_reads_write_order_and_each_storage_error() {
    workers::block_on(async {
        let store = RegolithStore::in_memory().unwrap();
        let lww = Lww::new("v1", b"doc", "field").unwrap();
        let mut seed = store.new_txn(false).await.unwrap();
        lww.merge(&mut *seed, &context(true), &delta(7, b"M")).await.unwrap();
        seed.commit().await.unwrap();

        let key = CRDTValueKey::new("v1", b"doc".to_vec(), "field");
        let v = key.bytes();
        let p = key.priority_key().bytes();
        let (gp, gv) = (("get", &p), ("get", &v));
        let (sp, sv, dv) = (("set", &p), ("set", &v), ("delete", &v));
        use MergeResult::{Applied, RejectedLowerPriority, RejectedTieBreak};
        for (create, incoming, data, result, path) in [
            (true, 1, b"A".as_slice(), Applied, vec![sv, sp]),
            (true, 1, b"", Applied, vec![dv, sp]),
            (false, 6, b"Z", RejectedLowerPriority { current: 7, incoming: 6 }, vec![gp]),
            (false, 7, b"", RejectedTieBreak, vec![gp, gv]),
            (false, 7, b"N", Applied, vec![gp, gv, sv, sp]),
            (false, 8, b"", Applied, vec![gp, dv, sp]),
            (false, 8, b"A", Applied, vec![gp, sv, sp]),
        ] {
            for position in 0..=path.len() {
                let fault = (position < path.len()).then_some(position);
                let txn = store.new_txn(false).await.unwrap();
                let mut trace = Trace { txn: &*txn, calls: Mutex::default(), fail_at: fault };
                let observed = lww.merge(&mut trace, &context(create), &delta(incoming, data)).await;
                let calls = trace.calls.into_inner().unwrap();
                let observed_path: Vec<_> = calls.iter().map(|(verb, key)| (*verb, key)).collect();
                assert_eq!(observed_path, path[..(position + 1).min(path.len())]);
                match fault {
                    Some(_) => assert!(matches!(observed, Err(Error::Storage(msg))
                        if msg.contains("injected register I/O failure"))),
                    None => assert_eq!(observed.unwrap(), result),
                }
                if fault.is_some() && path[position] == sp {
                    // The value change is staged before the failed priority
                    // write. Discarding the transaction removes that change.
                    let staged = txn.get(&v).await.unwrap();
                    assert_eq!(staged.as_deref(), (!data.is_empty()).then_some(data));
                    assert_eq!(lww.priority(&*txn).await.unwrap(), 7);
                    txn.discard();
                    let next = store.new_txn(true).await.unwrap();
                    assert_eq!(next.get(&v).await.unwrap().as_deref(), Some(&b"M"[..]));
                    assert_eq!(lww.priority(&*next).await.unwrap(), 7);
                }
            }
        }
    }).unwrap();
}
