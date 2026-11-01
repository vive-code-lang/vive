use std::mem;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, Mutex};

use async_trait::async_trait;
use cursor::Cursor;
use futures::{executor::block_on, FutureExt};
use query::mapper::{CursorPageInfoFields, OrderCondition, OrderDirection};
use query::plan::{CursorDirection, CursorNode};
use query::{document, error, mapper, plan, planner, Doc, DocumentMapping, PlanNode, QueryError, Result};
use serde_json::{json, Value};

// Match the pinned module's crate paths. The runner aliases its page-info DTO
// to the query crate's public type so it implements the same PlanNode trait.
mod doc { pub use query::Doc; }
#[path = "vive_cursor/original.rs"]
mod original;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Input { Row(&'static str), NoId, Error, End, Pending }

#[derive(Debug, PartialEq)]
enum Call { Init, Start, Next(Input), Value, Map, Close }

struct Source<'a> {
    script: &'a [Input],
    position: usize,
    current: Doc,
    mapping: DocumentMapping,
    calls: Arc<Mutex<Vec<Call>>>,
}

#[async_trait]
impl PlanNode for Source<'_> {
    async fn init(&mut self) -> Result<()> {
        self.calls.lock().unwrap().push(Call::Init);
        self.position = 0;
        Ok(())
    }
    async fn start(&mut self) -> Result<()> {
        self.calls.lock().unwrap().push(Call::Start);
        Ok(())
    }
    async fn next(&mut self) -> Result<bool> {
        let input = self.script.get(self.position).copied().unwrap_or(Input::End);
        self.position += 1;
        self.calls.lock().unwrap().push(Call::Next(input));
        let id = match input {
            Input::Row(id) => Some(json!(id)),
            Input::NoId => None,
            Input::Error => return Err(QueryError::internal("cursor source failed")),
            Input::End => return Ok(false),
            Input::Pending => return std::future::pending().await,
        };
        self.current = Doc::with_fields(vec![id, Some(json!([self.position])), Some(Value::Null)]);
        Ok(true)
    }
    fn value(&self) -> &Doc {
        self.calls.lock().unwrap().push(Call::Value);
        &self.current
    }
    async fn close(&mut self) -> Result<()> {
        self.calls.lock().unwrap().push(Call::Close);
        Ok(())
    }
    fn source(&self) -> Option<&dyn PlanNode> { None }
    fn document_map(&self) -> &DocumentMapping {
        self.calls.lock().unwrap().push(Call::Map);
        &self.mapping
    }
    fn kind(&self) -> &'static str { "cursorTestSource" }
}

#[derive(Clone, Copy, Debug)]
struct Page {
    direction: CursorDirection,
    seek: bool,
    limit: Option<u64>,
    boundary: Option<&'static str>,
    tokens: (bool, bool),
}

#[derive(Debug, PartialEq)]
enum Step { Init, Start, Next(Option<std::result::Result<bool, String>>), Close }

#[derive(Debug, PartialEq)]
struct Seen {
    step: Step,
    current: Vec<Option<Value>>,
    has_next: bool,
    has_prev: bool,
    start: Option<String>,
    end: Option<String>,
    fields: CursorPageInfoFields,
    iterations: u64,
    child: Vec<Call>,
}

fn observe(node: &dyn PlanNode, step: Step, calls: &Mutex<Vec<Call>>) -> Seen {
    let info = node.page_info().unwrap();
    Seen {
        step, current: node.value().fields().to_vec(), has_next: info.has_next,
        has_prev: info.has_prev, start: info.start_cursor, end: info.end_cursor,
        fields: info.fields, iterations: node.exec_info().iterations,
        child: mem::take(&mut *calls.lock().unwrap()),
    }
}

fn trace(case: Page, script: &'static [Input], reference: bool, calls: Arc<Mutex<Vec<Call>>>) -> Vec<Seen> {
    let mut mapping = DocumentMapping::new();
    mapping.add(1, "rank");
    mapping.add(2, "nullable");
    let source = Box::new(Source {
        script, position: 0, current: Doc::default(), mapping, calls: calls.clone(),
    });
    let fields = CursorPageInfoFields {
        has_next: Some("forward".into()), has_prev: Some("back".into()),
        start_cursor: case.tokens.0.then(|| "start".into()), end_cursor: case.tokens.1.then(|| "end".into()),
    };
    let order = ["rank", "nullable", "absent"].map(|name| OrderCondition::new(name, OrderDirection::Desc)).to_vec();
    let token = case.boundary.map(Cursor::from_doc_id);
    let (after, before) = match case.direction {
        CursorDirection::Forward => (token, None),
        CursorDirection::Backward => (None, token),
    };
    let mut node: Box<dyn PlanNode> = if reference {
        let dir = match case.direction {
            CursorDirection::Forward => original::CursorDirection::Forward,
            CursorDirection::Backward => original::CursorDirection::Backward,
        };
        Box::new(original::CursorNode::new(source, dir, case.limit, after, before, fields, order, case.seek))
    } else {
        Box::new(CursorNode::new(source, case.direction, case.limit, after, before, fields, order, case.seek))
    };
    let mut results = Vec::new();
    for _ in 0..2 {
        block_on(node.init()).unwrap();
        results.push(observe(&*node, Step::Init, &calls));
        block_on(node.start()).unwrap();
        results.push(observe(&*node, Step::Start, &calls));
        for _ in 0..script.len() + 3 {
            // A Pending scripted poll cancels this call. The next call resumes
            // the same node, making partial skip/buffer progress observable.
            let result = node.next().now_or_never().map(|r| r.map_err(|e| e.to_string()));
            results.push(observe(&*node, Step::Next(result), &calls));
        }
        block_on(node.close()).unwrap();
        results.push(observe(&*node, Step::Close, &calls));
    }
    results
}

fn compare(case: Page, script: &'static [Input]) -> Vec<Seen> {
    let actual = trace(case, script, false, Arc::default());
    let original = trace(case, script, true, Arc::default());
    assert_eq!(actual.len(), original.len());
    for (index, (a, b)) in actual.iter().zip(original.iter()).enumerate() {
        assert_eq!(a, b, "{case:?}, script={script:?}, step={index}");
    }
    actual
}

#[test]
fn cursor_rows_and_source_calls_match_original() {
    use CursorDirection::{Backward, Forward};
    use Input::{End, Error, NoId, Pending, Row};
    let scripts: &[&'static [Input]] = &[
        &[], &[Row("a"), Row("b"), Row("c"), Row("d")],
        &[NoId, Row("b"), Row("a"), Row("b")],
        &[Row("a"), Error, Row("b"), Pending, Row("c"), End, Row("d")],
    ];
    for &script in scripts {
        for direction in [Forward, Backward] {
            for seek in [false, true] {
                for boundary in [None, Some("b"), Some("absent")] {
                    for limit in [None, Some(0), Some(1), Some(2), Some(u64::MAX - 1)] {
                        for tokens in [(false, false), (true, false), (false, true), (true, true)] {
                            compare(Page { direction, seek, limit, boundary, tokens }, script);
                        }
                    }
                }
            }
        }
    }
}

fn first_page(trace: &[Seen]) -> (Vec<&str>, usize, &Seen) {
    let page = &trace[..trace.iter().position(|s| s.step == Step::Close).unwrap()];
    let mut rows = Vec::new();
    let mut polls = 0;
    for state in page {
        polls += state.child.iter().filter(|c| matches!(c, Call::Next(_))).count();
        if state.step == Step::Next(Some(Ok(true))) {
            rows.push(state.current[0].as_ref().unwrap().as_str().unwrap());
        }
    }
    (rows, polls, page.last().unwrap())
}

#[test]
fn cursor_lookahead_snapshots_and_cancelled_buffers() {
    use CursorDirection::{Backward, Forward};
    use Input::{Error, Pending, Row};
    let spec = Page { direction: Forward, seek: false, limit: Some(1), boundary: Some("b"), tokens: (true, true) };
    let stream = &[Row("a"), Row("b"), Row("c"), Row("d"), Error];
    let forward = compare(spec, stream);
    let (rows, polls, info) = first_page(&forward);
    assert_eq!((rows, polls, info.has_next, info.has_prev), (vec!["c"], 4, true, true));
    let first_row = forward.iter().find(|s| s.step == Step::Next(Some(Ok(true)))).unwrap();
    assert_eq!((&first_row.start, &first_row.end), (&None, &None));
    assert_eq!(info.start, info.end);
    let token = Cursor::decode(info.start.as_ref().unwrap()).unwrap();
    assert_eq!((token.doc_id.as_str(), token.direction.as_str()), ("c", ""));
    assert_eq!(token.keys.into_iter().collect::<Vec<_>>(),
               vec![("nullable".into(), Value::Null), ("rank".into(), json!([3]))]);

    let missing = Page { boundary: Some("missing"), ..spec };
    let missing_trace = compare(missing, &[Row("a"), Row("b")]);
    let (rows, polls, info) = first_page(&missing_trace);
    assert_eq!((rows, polls, info.has_next, info.has_prev), (vec![], 3, false, false));
    let indexed_trace = compare(Page { seek: true, ..missing }, stream);
    let (rows, polls, info) = first_page(&indexed_trace);
    assert_eq!((rows, polls, info.has_next, info.has_prev), (vec!["a"], 2, true, true));

    let fast = Page { direction: Backward, seek: true, limit: Some(2), ..spec };
    let fast_trace = compare(fast, &[Row("d"), Row("c"), Row("b"), Error]);
    let (rows, polls, info) = first_page(&fast_trace);
    assert_eq!((rows, polls, info.has_next, info.has_prev), (vec!["c", "d"], 3, true, true));
    let first_row = fast_trace.iter().find(|s| s.step == Step::Next(Some(Ok(true)))).unwrap();
    assert_eq!((&first_row.start, &first_row.end), (&info.start, &info.end));

    // Slow fill appends rows to the persistent window. Fast fill assembles a
    // local vector and loses its partial collection on error or cancellation.
    for (seek, expected) in [(false, vec!["a", "b", "c"]), (true, vec!["c"])] {
        let case = Page { direction: Backward, seek, limit: None, boundary: None, ..spec };
        let result = compare(case, &[Row("a"), Error, Row("b"), Pending, Row("c")]);
        assert!(result.iter().any(|s| matches!(s.step, Step::Next(None))));
        assert!(result.iter().any(|s| matches!(s.step, Step::Next(Some(Err(_))))));
        assert_eq!(first_page(&result).0, expected);
    }
}

#[test]
fn cursor_direct_u64_limit_matches_pinned_overflow_mode() {
    use CursorDirection::{Backward, Forward};
    let max = Page { direction: Forward, seek: false, limit: Some(u64::MAX), boundary: None, tokens: (true, true) };
    compare(max, &[Input::Row("a")]);
    for seek in [false, true] {
        // Both pinned backward paths calculate limit + 1 before touching the
        // child. Preserve the build profile's overflow behavior at this boundary.
        let case = Page { direction: Backward, seek, ..max };
        let run = |reference| {
            let calls = Arc::new(Mutex::default());
            let result = catch_unwind(AssertUnwindSafe(|| trace(case, &[Input::Row("a")], reference, calls.clone())));
            if result.is_err() {
                assert!(calls.lock().unwrap().is_empty(), "overflow polled the child (seek={seek})");
            }
            result
        };
        match (run(true), run(false)) {
            (Ok(original), Ok(actual)) => assert_eq!(actual, original),
            (Err(_), Err(_)) => {}
            _ => panic!("different backward u64::MAX overflow behavior (seek={seek})"),
        }
    }
}
