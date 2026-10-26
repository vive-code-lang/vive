//! One harness compiled against each arm's actual query crate.
#![allow(unexpected_cfgs)]

use std::collections::BTreeMap;
use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;

use async_trait::async_trait;
use cursor::Cursor;
use futures::executor::block_on;
use query::mapper::{CursorPageInfoFields, OrderCondition, OrderDirection};
use query::plan::{CursorDirection, CursorNode};
use query::planner::index_selection::CursorSeek;
use query::{Doc, DocumentMapping, LimitNode, PlanNode, Result};
use serde_json::{json, Value};

#[cfg(query_policy_audit)]
mod allocations {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
    pub struct Counting;
    static ACTIVE: AtomicBool = AtomicBool::new(false);
    static CALLS: AtomicU64 = AtomicU64::new(0);
    static BYTES: AtomicU64 = AtomicU64::new(0);
    static FREES: AtomicU64 = AtomicU64::new(0);
    static REALLOCS: AtomicU64 = AtomicU64::new(0);
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            if ACTIVE.load(Relaxed) {
                CALLS.fetch_add(1, Relaxed);
                BYTES.fetch_add(layout.size() as u64, Relaxed);
            }
            unsafe { System.alloc(layout) }
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            if ACTIVE.load(Relaxed) {
                CALLS.fetch_add(1, Relaxed);
                BYTES.fetch_add(layout.size() as u64, Relaxed);
            }
            unsafe { System.alloc_zeroed(layout) }
        }
        unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
            if ACTIVE.load(Relaxed) { FREES.fetch_add(1, Relaxed); }
            unsafe { System.dealloc(pointer, layout) }
        }
        unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
            if ACTIVE.load(Relaxed) {
                REALLOCS.fetch_add(1, Relaxed);
                BYTES.fetch_add(size as u64, Relaxed);
            }
            unsafe { System.realloc(pointer, layout, size) }
        }
    }
    pub fn start() {
        for counter in [&CALLS, &BYTES, &FREES, &REALLOCS] { counter.store(0, Relaxed); }
        ACTIVE.store(true, Relaxed);
    }
    pub fn finish() -> [u64; 4] {
        ACTIVE.store(false, Relaxed);
        [CALLS.load(Relaxed), BYTES.load(Relaxed), FREES.load(Relaxed), REALLOCS.load(Relaxed)]
    }
}

#[cfg(query_policy_audit)]
#[global_allocator]
static ALLOCATOR: allocations::Counting = allocations::Counting;

#[cfg(query_policy_trace)]
static CHILD_POLLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

// Setup stays outside each initialized interval. Both phases use the same
// bounded batch schedule, so repetitions never accumulate unbounded live nodes.
const BATCH_SIZE: usize = 1024;

#[derive(Clone, Copy)]
enum Policy {
    Limit { limit: Option<u64>, offset: u64 },
    Backward { indexed: bool, before: Option<usize> },
}

#[derive(Clone, Copy)]
struct Case { name: &'static str, rows: usize, policy: Policy }

const CASES: [Case; 12] = [
    Case { name: "empty_limit", rows: 0, policy: Policy::Limit { limit: None, offset: 0 } },
    Case { name: "immediate_stop", rows: 4096, policy: Policy::Limit { limit: Some(0), offset: 0 } },
    Case { name: "single_row", rows: 1, policy: Policy::Limit { limit: Some(1), offset: 0 } },
    Case { name: "offset_page", rows: 4096, policy: Policy::Limit { limit: Some(64), offset: 2048 } },
    Case { name: "exhausted_offset", rows: 4096, policy: Policy::Limit { limit: Some(64), offset: 4097 } },
    Case { name: "full_stream", rows: 65536, policy: Policy::Limit { limit: None, offset: 0 } },
    Case { name: "empty_indexed", rows: 0, policy: Policy::Backward { indexed: true, before: Some(0) } },
    Case { name: "single_indexed", rows: 1, policy: Policy::Backward { indexed: true, before: Some(1) } },
    Case { name: "indexed_page", rows: 4096, policy: Policy::Backward { indexed: true, before: Some(4096) } },
    Case { name: "slow_page", rows: 4096, policy: Policy::Backward { indexed: false, before: None } },
    Case { name: "slow_boundary", rows: 4096, policy: Policy::Backward { indexed: false, before: Some(2048) } },
    Case { name: "slow_long", rows: 65536, policy: Policy::Backward { indexed: false, before: None } },
];

fn doc_id(rank: usize) -> String { format!("query-policy-{rank:08}") }

struct Source {
    rows: Arc<[Doc]>,
    position: usize,
    current: Option<usize>,
    reverse_end: Option<usize>,
    fetch_limit: Option<usize>,
    empty: Doc,
    mapping: DocumentMapping,
}

#[async_trait]
impl PlanNode for Source {
    async fn init(&mut self) -> Result<()> {
        self.position = 0;
        self.current = None;
        Ok(())
    }
    async fn start(&mut self) -> Result<()> { Ok(()) }
    async fn next(&mut self) -> Result<bool> {
        #[cfg(query_policy_trace)]
        CHILD_POLLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let end = self.reverse_end.unwrap_or(self.rows.len());
        if self.position == end || self.fetch_limit == Some(self.position) { return Ok(false); }
        self.current = Some(if self.reverse_end.is_some() { end - self.position - 1 } else { self.position });
        self.position += 1;
        Ok(true)
    }
    fn value(&self) -> &Doc { self.current.map_or(&self.empty, |i| &self.rows[i]) }
    async fn close(&mut self) -> Result<()> { Ok(()) }
    fn source(&self) -> Option<&dyn PlanNode> { None }
    fn document_map(&self) -> &DocumentMapping { &self.mapping }
    fn kind(&self) -> &'static str { "queryPolicySource" }
    fn set_cursor_seek(&mut self, seek: CursorSeek) -> bool {
        // This source uses an eight-byte rank key, not a storage index. Accept
        // only a matching, exclusive reverse seek at a real fixture document.
        if seek.expected_index_name != "query_policy_rank" || seek.inclusive || !seek.reversed {
            return false;
        }
        let Ok(key) = <[u8; 8]>::try_from(seek.seek_key.as_slice()) else { return false; };
        let rank = u64::from_be_bytes(key);
        let Ok(boundary) = usize::try_from(rank) else { return false; };
        let Some(row) = self.rows.get(boundary) else { return false; };
        if row.doc_id() != seek.boundary_doc_id.as_deref() || row.get(1).and_then(Value::as_u64) != Some(rank) {
            return false;
        }
        self.reverse_end = Some(boundary);
        self.fetch_limit = seek.fetch_limit.map(|limit| usize::try_from(limit).unwrap());
        true
    }
}

fn node(case: Case, rows: &Arc<[Doc]>) -> Box<dyn PlanNode> {
    let mut mapping = DocumentMapping::new();
    mapping.add(1, "rank");
    mapping.add(2, "payload");
    let mut source = Box::new(Source {
        rows: Arc::clone(rows), position: 0, current: None, reverse_end: None,
        fetch_limit: None, empty: Doc::default(), mapping,
    });
    match case.policy {
        Policy::Limit { limit, offset } => Box::new(LimitNode::new(source, limit, offset)),
        Policy::Backward { indexed, before } => {
            let before = before.map(|rank| Cursor {
                doc_id: rows[rank].doc_id().unwrap().to_owned(),
                keys: if indexed { BTreeMap::from([("rank".into(), rows[rank].get(1).unwrap().clone())]) } else { BTreeMap::new() },
                direction: String::new(),
            });
            let limit = if case.name == "single_indexed" { 1 } else { 64 };
            let index_seek_active = if indexed {
                let cursor = before.as_ref().unwrap();
                source.set_cursor_seek(CursorSeek {
                    seek_key: cursor.keys["rank"].as_u64().unwrap().to_be_bytes().to_vec(),
                    boundary_doc_id: Some(cursor.doc_id.clone()), inclusive: false, reversed: true,
                    expected_index_name: "query_policy_rank".into(), fetch_limit: Some(limit + 1),
                })
            } else { false };
            assert_eq!(index_seek_active, indexed);
            Box::new(CursorNode::new(source, CursorDirection::Backward, Some(limit), None, before,
                CursorPageInfoFields { has_next: Some("hasNext".into()), has_prev: Some("hasPrev".into()),
                    start_cursor: Some("startCursor".into()), end_cursor: Some("endCursor".into()) },
                vec![OrderCondition::new("rank", OrderDirection::Asc)], index_seek_active))
        }
    }
}

#[derive(Default)]
struct Seen {
    digest: u64,
    count: u64,
    calls: u64,
    #[cfg(query_policy_trace)]
    rows: Vec<Vec<Option<Value>>>,
    #[cfg(query_policy_trace)]
    page: Option<Value>,
}

fn fold(value: u64, word: u64) -> u64 { value.rotate_left(7).wrapping_add(word) }

fn fold_string(digest: &mut u64, value: &str) {
    *digest = fold(*digest, value.len() as u64);
    for byte in value.bytes() { *digest = fold(*digest, u64::from(byte)); }
}

// Typed tags and lengths preserve value/field boundaries. The same consumer is
// used in every arm; it reads the complete ID, rank and payload without making
// a serialized copy. This digest is an observation, not a collision-free proof.
fn fold_json(digest: &mut u64, value: &Value) {
    match value {
        Value::Null => *digest = fold(*digest, 0),
        Value::Bool(value) => *digest = fold(fold(*digest, 1), u64::from(*value)),
        Value::Number(value) => {
            if let Some(value) = value.as_u64() {
                *digest = fold(fold(*digest, 2), value);
            } else if let Some(value) = value.as_i64() {
                *digest = fold(fold(*digest, 3), value as u64);
            } else {
                *digest = fold(fold(*digest, 4), value.as_f64().unwrap().to_bits());
            }
        }
        Value::String(value) => {
            *digest = fold(*digest, 5);
            fold_string(digest, value);
        }
        Value::Array(values) => {
            *digest = fold(fold(*digest, 6), values.len() as u64);
            for value in values { fold_json(digest, value); }
        }
        Value::Object(values) => {
            *digest = fold(fold(*digest, 7), values.len() as u64);
            for (key, value) in values {
                fold_string(digest, key);
                fold_json(digest, value);
            }
        }
    }
}

async fn consume(node: &mut dyn PlanNode) -> Result<Seen> {
    let mut seen = Seen::default();
    loop {
        seen.calls += 1;
        if !node.next().await? { break; }
        let fields = black_box(node.value().fields());
        seen.digest = fold(fold(seen.digest, 8), fields.len() as u64);
        for field in fields {
            seen.digest = fold(seen.digest, u64::from(field.is_some()));
            if let Some(value) = field { fold_json(&mut seen.digest, value); }
        }
        seen.count += 1;
        #[cfg(query_policy_trace)]
        seen.rows.push(fields.to_vec());
    }
    if let Some(info) = node.page_info() {
        seen.digest = fold(fold(seen.digest, 9), u64::from(info.has_next) + 2 * u64::from(info.has_prev));
        for token in [&info.start_cursor, &info.end_cursor] {
            seen.digest = fold(seen.digest, u64::from(token.is_some()));
            if let Some(token) = token { fold_string(&mut seen.digest, token); }
        }
        #[cfg(query_policy_trace)]
        {
            seen.page = Some(json!({"hasNext": info.has_next, "hasPrev": info.has_prev,
                "startCursor": info.start_cursor, "endCursor": info.end_cursor}));
        }
    } else { seen.digest = fold(seen.digest, 10); }
    Ok(seen)
}

async fn initialize(case: Case, rows: &Arc<[Doc]>) -> Result<Box<dyn PlanNode>> {
    let mut node = node(case, rows);
    let result = async { node.init().await?; node.start().await }.await;
    if let Err(error) = result {
        let _ = node.close().await;
        drop(node);
        return Err(error);
    }
    Ok(node)
}

async fn consume_and_drop(mut node: Box<dyn PlanNode>) -> Result<Seen> {
    let result = consume(&mut *node).await;
    let closed = node.close().await;
    drop(node);
    let seen = result?;
    closed?;
    Ok(seen)
}

// This harness intentionally targets the frozen Linux run environment.
#[repr(C)]
struct Timespec { seconds: std::ffi::c_long, nanos: std::ffi::c_long }
unsafe extern "C" { fn clock_gettime(clock: std::ffi::c_int, value: *mut Timespec) -> std::ffi::c_int; }
fn cpu_ns() -> u64 {
    let mut time = Timespec { seconds: 0, nanos: 0 };
    assert_eq!(unsafe { clock_gettime(2, &mut time) }, 0);
    time.seconds as u64 * 1_000_000_000 + time.nanos as u64
}

fn execute(case: Case, phase: &str, repetitions: usize) -> Result<()> {
    assert!(matches!(phase, "fresh" | "initialized"));
    assert!(repetitions > 0);
    let fixture_rows = case.rows + usize::from(matches!(case.policy, Policy::Backward { indexed: true, .. }));
    let rows: Arc<[Doc]> = (0..fixture_rows).map(|rank| {
        Doc::with_fields(vec![Some(json!(doc_id(rank))), Some(json!(rank)), Some(json!("x".repeat(64)))])
    }).collect::<Vec<_>>().into();
    // One immutable fixture is shared by bounded node batches. Fixture and
    // batch-vector allocation are outside both measurement boundaries.
    #[cfg(query_policy_trace)]
    CHILD_POLLS.store(0, std::sync::atomic::Ordering::Relaxed);
    let mut digest = 0_u64;
    let mut total_rows = 0;
    let mut completed = 0;
    let mut attempted = 0_usize;
    let mut initialized = 0_usize;
    let mut intervals = 0_usize;
    let mut elapsed = 0;
    let mut cpu = 0;
    let mut last = Seen::default();
    let mut error = None;
    let mut failure_stage = None;
    #[cfg(query_policy_audit)]
    let mut allocation_counts = [0_u64; 4];
    while completed < repetitions && error.is_none() {
        let batch = (repetitions - completed).min(BATCH_SIZE);
        let mut prepared = Vec::with_capacity(batch);
        if phase == "initialized" {
            for _ in 0..batch {
                match block_on(initialize(case, &rows)) {
                    Ok(node) => { prepared.push(Some(node)); initialized += 1; }
                    Err(failure) => { error = Some(failure); failure_stage = Some("setup"); break; }
                }
            }
        }
        if error.is_none() {
            #[cfg(query_policy_audit)]
            allocations::start();
            let cpu_start = cpu_ns();
            let start = Instant::now();
            for repeat in 0..batch {
                attempted += 1;
                let result = block_on(async {
                    let node = if phase == "fresh" { initialize(case, &rows).await? }
                        else { prepared[repeat].take().unwrap() };
                    consume_and_drop(node).await
                });
                match result {
                    Ok(seen) => {
                        last = seen;
                        digest = fold(digest, last.digest);
                        total_rows += last.count;
                        completed += 1;
                    }
                    Err(failure) => { error = Some(failure); failure_stage = Some("measured"); break; }
                }
            }
            elapsed += start.elapsed().as_nanos() as u64;
            cpu += cpu_ns() - cpu_start;
            intervals += 1;
            #[cfg(query_policy_audit)]
            for (sum, count) in allocation_counts.iter_mut().zip(allocations::finish()) { *sum += count; }
        }
        // Only an unsuccessful batch can leave unconsumed prepared nodes.
        // Close and destroy these outside measurement before reporting failure.
        for mut node in prepared.into_iter().flatten() {
            let _ = block_on(node.close());
            drop(node);
        }
    }
    #[cfg(query_policy_audit)]
    let allocation_counts = Some(allocation_counts);
    #[cfg(not(query_policy_audit))]
    let allocation_counts: Option<[u64; 4]> = None;
    #[cfg(query_policy_trace)]
    let child_polls = Some(CHILD_POLLS.load(std::sync::atomic::Ordering::Relaxed));
    #[cfg(not(query_policy_trace))]
    let child_polls: Option<u64> = None;
    #[cfg(query_policy_trace)]
    let observation = Some(json!({"rows": last.rows, "page_info": last.page}));
    #[cfg(not(query_policy_trace))]
    let observation: Option<Value> = None;
    println!("{}", json!({"case": case.name, "phase": phase, "requested": repetitions,
        "attempted": attempted, "completed": completed, "initialized_outside_timing": initialized,
        "batch_limit": BATCH_SIZE, "timed_intervals": intervals, "fixture_rows": fixture_rows,
        "eligible_child_rows": case.rows, "error": error.as_ref().map(ToString::to_string),
        "failure_stage": failure_stage,
        "elapsed_ns": elapsed, "cpu_ns": cpu, "digest": digest, "rows_total": total_rows,
        "next_calls_last": last.calls, "child_polls": child_polls,
        "observation": observation,
        "allocations": allocation_counts}));
    error.map_or(Ok(()), Err)
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("--list") {
        println!("{}", json!(CASES.iter().map(|c| c.name).collect::<Vec<_>>()));
        return Ok(());
    }
    let case = *CASES.iter().find(|c| c.name == args[1]).unwrap();
    let repetitions = args[3].parse().unwrap();
    #[cfg(query_policy_trace)]
    {
        assert_eq!(args.get(4).map(String::as_str), Some("trace"));
        assert_eq!(repetitions, 1);
    }
    #[cfg(not(query_policy_trace))]
    assert!(args.get(4).is_none(), "trace requires a separate --cfg query_policy_trace build");
    execute(case, &args[2], repetitions)
}
