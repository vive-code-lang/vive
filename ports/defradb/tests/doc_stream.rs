use async_trait::async_trait;
use db::read::autocommit::AutoCommitDocStream;
use db::DB;
use document::Document;
use futures::FutureExt;
use query::{doc_stream::DocStream, error::Result};
use std::sync::Arc;
use storage::RegolithStore;

struct PendingClose(Arc<u64>);

#[async_trait]
impl DocStream for PendingClose {
    async fn next(&mut self) -> Result<Option<(Document, bool)>> {
        Ok(None)
    }

    fn index_fetches(&self) -> u64 {
        *self.0
    }

    async fn close(&mut self) -> Result<()> {
        std::future::pending().await
    }
}

#[test]
fn next_releases_the_transaction_after_a_cancelled_close() {
    workers::block_on(async {
        let db = DB::new(RegolithStore::in_memory().unwrap()).unwrap();
        let txn = db.new_txn(true).await.unwrap();
        let fetches = Arc::new(19);
        let inner = Arc::downgrade(&fetches);
        let mut stream = AutoCommitDocStream::new(Box::new(PendingClose(fetches)), txn);

        assert!(stream.close().now_or_never().is_none());
        assert!(inner.upgrade().is_none());
        assert_eq!(stream.index_fetches(), 19);
        assert!(!stream.txn_released());

        assert!(stream.next().await.unwrap().is_none());
        assert!(stream.txn_released());
        assert_eq!(stream.index_fetches(), 19);
    }).unwrap()
}
