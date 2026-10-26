use std::sync::{Arc, Mutex};

use async_trait::async_trait;
use futures::executor::block_on;
use query::{document, error, plan, planner};
use query::{Doc, DocumentMapping, LimitNode, PlanNode, QueryError, Result};
use serde_json::{json, Value};

// The runner copies this file verbatim from the pin before applying the port.
#[allow(dead_code)]
#[path = "vive_limit/original.rs"]
mod original;

#[derive(Clone, Copy, Debug)]
enum Input {
    Row(u8),
    Error,
    End,
    Pending,
}

struct Source {
    rows: Vec<Input>,
    position: usize,
    doc: Doc,
    mapping: DocumentMapping,
    calls: Arc<Mutex<Vec<&'static str>>>,
}

#[async_trait]
impl PlanNode for Source {
    async fn init(&mut self) -> Result<()> {
        self.calls.lock().unwrap().push("init");
        self.position = 0;
        Ok(())
    }

    async fn start(&mut self) -> Result<()> {
        self.calls.lock().unwrap().push("start");
        Ok(())
    }

    async fn next(&mut self) -> Result<bool> {
        self.calls.lock().unwrap().push("poll");
        let row = self.rows.get(self.position).copied().unwrap_or(Input::End);
        self.position += 1;
        match row {
            Input::Row(id) => {
                self.doc = Doc::with_fields(vec![Some(json!(id.to_string())), Some(json!([id]))]);
                Ok(true)
            }
            Input::Error => Err(QueryError::internal("source read failed")),
            Input::End => Ok(false),
            Input::Pending => std::future::pending().await,
        }
    }

    fn value(&self) -> &Doc {
        self.calls.lock().unwrap().push("value");
        &self.doc
    }

    async fn close(&mut self) -> Result<()> {
        self.calls.lock().unwrap().push("close");
        Ok(())
    }

    fn source(&self) -> Option<&dyn PlanNode> { None }
    fn document_map(&self) -> &DocumentMapping { &self.mapping }
    fn kind(&self) -> &'static str { "scriptedSource" }
}

#[derive(Debug, PartialEq)]
struct Next {
    result: std::result::Result<bool, String>,
    retained: Vec<Option<Value>>,
    iterations: u64,
    // Marks which source calls belong to this invocation, including failed pulls.
    source_call_count: usize,
}

#[derive(Debug, PartialEq)]
struct Trace {
    next: Vec<Next>,
    calls: Vec<&'static str>,
    explain: Value,
    execute: Value,
}

fn run<N: PlanNode>(rows: &[Input], wrap: impl FnOnce(Box<dyn PlanNode>) -> N) -> Trace {
    let calls = Arc::new(Mutex::new(Vec::new()));
    let source = Source {
        rows: rows.to_vec(),
        position: 0,
        doc: Doc::default(),
        mapping: DocumentMapping::new(),
        calls: calls.clone(),
    };
    let mut node = wrap(Box::new(source));
    let mut next = Vec::new();
    block_on(async {
        for _ in 0..2 {
            node.init().await.unwrap();
            node.start().await.unwrap();
            for _ in 0..rows.len() + 2 {
                next.push(Next {
                    result: node.next().await.map_err(|err| err.to_string()),
                    retained: node.value().fields().to_vec(),
                    iterations: node.exec_info().iterations,
                    source_call_count: calls.lock().unwrap().len(),
                });
            }
            node.close().await.unwrap();
        }
    });
    let calls = calls.lock().unwrap().clone();
    Trace { next, calls, explain: node.explain(), execute: node.explain_execute() }
}

#[test]
fn compare_pinned_limit_node_source_traces() {
    use Input::{End, Error, Row};
    let scripts: &[&[Input]] = &[
        &[],
        &[Row(1), Row(2), Row(3)],
        &[Error, Row(1), Error, Row(2)],
        &[Row(1), Error, Row(2), Row(3), Error],
        &[End, Row(1), End, Row(2)],
    ];
    for rows in scripts {
        for limit in [None, Some(0), Some(1), Some(2), Some(4), Some(u64::MAX)] {
            for offset in [0, 1, 2, 4, u64::MAX] {
                let reference = run(rows, |source| original::LimitNode::new(source, limit, offset));
                let port = run(rows, |source| LimitNode::new(source, limit, offset));
                assert_eq!(port, reference, "rows={rows:?}, limit={limit:?}, offset={offset}");
            }
        }
    }
}

#[test]
fn cancellation_after_skipping_a_row_preserves_progress() {
    use std::task::Context;
    use futures::task::noop_waker;
    use Input::{Error, Pending, Row};

    fn cancel<N: PlanNode>(wrap: impl FnOnce(Box<dyn PlanNode>) -> N) -> (Vec<&'static str>, String, u64) {
        let calls = Arc::new(Mutex::new(Vec::new()));
        let mut node = wrap(Box::new(Source {
            rows: vec![Row(1), Pending, Row(2), Error], position: 0,
            doc: Doc::default(), mapping: DocumentMapping::new(), calls: calls.clone(),
        }));
        block_on(node.init()).unwrap();
        block_on(node.start()).unwrap();
        let waker = noop_waker();
        let mut next = node.next();
        assert!(next.as_mut().poll(&mut Context::from_waker(&waker)).is_pending());
        drop(next);

        assert!(block_on(node.next()).unwrap());
        let id = node.value().doc_id().unwrap().to_owned();
        assert!(!block_on(node.next()).unwrap());
        block_on(node.close()).unwrap();
        let calls = calls.lock().unwrap().clone();
        (calls, id, node.exec_info().iterations)
    }

    let reference = cancel(|source| original::LimitNode::new(source, Some(1), 1));
    let port = cancel(|source| LimitNode::new(source, Some(1), 1));
    assert_eq!(port, reference);
    assert_eq!(port.1, "2");
}
