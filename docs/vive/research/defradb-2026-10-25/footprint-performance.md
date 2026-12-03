# DefraDB footprint, performance and compiler-design evidence

Researcher: DefraLens / footprint-performance. Source inspection on 2026-10-25. No local application build, benchmark, dependency installation or source modification was performed for this memo. Current-head upstream CI artifacts were retrieved and inspected; their provenance and limitations are below.

## Main conclusion

The strongest language-design lesson is **make the cost boundary explicit**. A program must expose which capabilities root its dependency graph, which operations allocate or suspend, which representations and operation bodies can be shared, and which host owns scheduling and allocation. A smaller syntax, a garbage-collector-free implementation, or an ahead-of-time compiler does not by itself establish a smaller complete deployment.

For the first port, use a synchronous, request-scoped planning component called once per query from Rust. Keep Rust's storage, network reactor and execution engine. That gives Vive a real workload involving recursive data, ownership, sum types and deterministic decisions without making a foreign call per row or forcing it to replace Tokio, libp2p or Wasmtime. Treat this as a language/interop acceptance milestone; measure its actual contribution before claiming an application size or throughput win.

## Evidence identities and limits

| Evidence | Identity | Meaning |
| --- | --- | --- |
| Current Rust source inspected | `76e33a06a85d4e5108a59f2aac92070df70e51de` | Latest remote main obtained for this study |
| Current Go source inspected | `a19570c8200a4e4d98fb572183157e828379cb98` | Latest remote develop obtained for this study |
| Earlier measured Rust application | `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14` | Different source; do not relabel its bytes as current |
| Earlier measured Go application | `a19570c8200a4e4d98fb572183157e828379cb98` | Same Git pin, but measurement remains a retained historical experiment |
| Vive repository context | `24c01c056e8c6a5c406d775234351200fd46a930` | Numeric frontend and independent systems core coexist; not an integrated production compiler |

Historical records are in [Vive baseline report](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L5) and [sharing experiment](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/14-size-optimization.md?plain=1#L54). Their measurements were inspected, not rerun.

### Current-head upstream measurements, retrieved live

The [Performance run 40167502469](https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502469) ran on a push of the exact inspected Rust SHA. It started `2026-10-25T05:59:44Z`, completed successfully at `06:28:43Z`, and its aggregate record is dated `06:28:15Z`. The aggregate names rustc 1.99.1 and target `x86_64-unknown-linux-gnu`. Its host record describes the collection process; it does not independently establish the CPU of every separate matrix benchmark runner.

Retrieved artifact IDs: size `12589995382`, planner `12589045673`, query end-to-end `12589150868`, aggregate platform `12589326860`. The exact records, job IDs, source pin, per-job and aggregate guards, and a toolchain log excerpt are preserved in [current-ci-metrics.json](current-ci-metrics.json). These are upstream results, not measurements on the present research host.

| Current-head upstream artifact | Reported bytes | Exact scope |
| --- | ---: | --- |
| `defra, raw` | 60,409,504 | Default release CLI |
| `defra-wasm, raw` | 11,828,667 | The `.wasm` module only |
| `defra-wasm, gzip` | 4,680,196 | gzip level 9 of that module |
| `defra-wasm, brotli` | 3,351,431 | Brotli quality 11 of that module |

Despite the artifact family's title mentioning shipped artifacts, this workflow builds **default** CLI, whereas release publication builds `release-full`. The browser size command weighs `defra_wasm_bg.wasm`, not the generated JavaScript, declarations, serving stack or other deployment assets. These bytes therefore do not replace a matched full-deployment comparison. [Exact build and size inputs](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/perf.yml#L285-L299), [compression implementation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/perf-site/artifact_sizes.py#L32-L47).

Current planner median estimates are 1.215 microseconds for simple scan planning, 3.308 for equality, 4.010 for range, and 5.526 for one nested join. Current `query_e2e` medians include 0.534 milliseconds for scan-all over 100 documents and 26.026 milliseconds over 5,000. These are distinct fixtures, so their ratio is not a valid measurement of planner share inside the end-to-end request. They do make it important to measure ABI overhead: a many-microsecond serialization bridge could exceed pure planning time on small requests.

**Timing trust qualification:** the standalone planner and query artifacts contain passing pre-run load guards, but the aggregate record labels their timing families `contaminated`. This is intentional source policy: if any matrix runner's guard fails, the collection step downgrades all timing families for that platform. Here the selected failing guard reported load 2.36 on four cores versus a ceiling of 2.00. Retain that qualification; do not convert these medians into a comparative speedup claim. [Aggregate guard policy](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/perf.yml#L374-L389), [collector applies the guard](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/perf/src/bin/collect.rs#L48-L86).

The same aggregate's deterministic allocation family reports 1,224.01 allocations per document create, 149 per get-by-ID, 36 for document-to-map, and 76 for document-from-JSON in its 16-field, 200-operation fixture. These include process/runtime work and are diagnostic ceilings, not attribution to a single function. They are a stronger reason to investigate ownership and materialization than to optimize integer syntax.

## 1. What is actually being shipped

### Capabilities are a graph, not a top-level switch

The current Rust CLI advertises `default = []`, but directly depends on `db` with that crate's defaults enabled; `db` defaults to `p2p`, `native` and `wasmtime-runtime`. CLI also directly selects libp2p and requires Lens, query, HTTP, workers and edge. Consequently, `cargo build -p cli --no-default-features` is **not** a transportless or Lens-free database. The flag changes only the selected crate's default features. [CLI manifest](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/cli/Cargo.toml#L22-L51), [CLI features](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/cli/Cargo.toml#L136-L152), [database defaults](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/Cargo.toml#L14-L18).

| Product path | Source-selected capabilities | Consequence for comparison |
| --- | --- | --- |
| Default CLI | Native storage/query, libp2p, Lens; optional features absent | Real server/application baseline, not a minimal kernel |
| `release-full` CLI | Default functionality plus Postgres, Vera and Orbis | This is what the release workflow builds; it does not automatically include Iroh or OpenTelemetry |
| Desktop full FFI | `native,wasmtime-runtime,vera,libp2p` | Native shared library with migration and chain ACP roots |
| Desktop lean FFI | `native,libp2p` | Different capability bundle; excludes Lens execution and Vera |
| iOS Iroh FFI | `iroh,native,vera,libp2p` | No `wasmtime-runtime`; not a strict superset of desktop full FFI |
| `defra-node` default | `native,vera,wasmtime-runtime`; HTTP and P2P opt-in | Embedded node differs from CLI and mobile assembly |
| Browser | `db` without defaults, browser storage flag, Iroh transport, JS adapters | Different execution environment and transport; not native server parity by construction |

The release workflow is definitive for release bundles: [CLI build](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L72-L85), [desktop FFI matrix](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L154-L208), [iOS matrix](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L312-L324). The source writes a capability manifest alongside each FFI archive: [manifest generation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L290-L297).

The language-design requirement is a resolved capability manifest for the actual artifact, including transitive defaults and target adapters. The compiler or package tool should explain why a runtime is retained. Merely giving users many flags is insufficient.

### Portable storage is not a dependency-free native application

The storage manifest has one engine, Regolith, and a `wasm` marker rather than competing backend feature selections. This is useful architectural evidence for keeping storage semantics stable across hosts. It does not establish that every full-node dependency is pure Rust or supported on every target. [Storage manifest](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/Cargo.toml#L13-L73).

Native release preparation installs OpenSSL and D-Bus development packages and protobuf tooling. Some requirements may serve build-only or selected features, so that installation list is not itself a linked-dependency report. CLI also selects a native process allocator, and its keyring defaults to the OS backend. [Release setup](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L43-L70), [allocator](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/cli/src/main.rs#L15-L20), [keyring target adapters](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/keyring/Cargo.toml#L14-L51).

For Vive, distinguish source portability, build-tool portability, linkability, runtime capability, and measured performance. A portable byte-span kernel can succeed on a target while a node fails because no keyring, filesystem, reactor, crypto provider or transport adapter exists.

## 2. What existing size evidence does and does not establish

The retained historical application measurements are:

| Historical artifact | File bytes | Executable-section bytes |
| --- | ---: | ---: |
| Go upstream `make` CLI | 281,161,648 | 96,222,713 |
| Go stripped control | 196,310,904 | 96,222,713 |
| Rust upstream default release CLI | 60,249,696 | 46,974,969 |

These are not matched bundles, not installed footprint, and not RSS. The Go binary carries substantial symbols/debug/runtime metadata; stripping changes file bytes without changing the executable section. Its dependency graph also includes native Wasmtime through a Go binding. The Rust CLI's default differs from its release-full and FFI products. No ratio here estimates the causal advantage of the Rust language or Vive. [Recorded evidence and limits](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L16), [Go dependencies including Wasmtime](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/go.mod#L5-L79), [Wasmtime Go binding](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/go.mod#L152).

The earlier Rust attribution identified `db` at roughly 6.28 MB, `core` at 6.24 MB, `p2p` at 3.01 MB and `query` at 2.82 MB of uniquely covered executable ranges. These named-prefix buckets are orientation, not independent removable components: generics, inlining and shared code cross the boundary. In particular, even removing every symbol named `query` would not imply removal of every query cost, and a tiny planner rewrite will not remove the entire query crate. [Attribution methodology and values](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L30).

The matched conservative identical-code-folding control saved **zero** file or executable-section bytes in that earlier Rust build. Therefore “turn on linker folding” is not an evidence-backed next solution for this workload. The release already selects O3, fat LTO, one codegen unit and stripping, while several compiler/network/CLI packages use size optimization. Current source preserves those choices and `overflow-checks = true`. [Historical control](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L121), [current profile](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/Cargo.toml#L230-L252), [package-specific size tuning](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/Cargo.toml#L254-L314).

Two apparently easy savings would alter the product. First, historical Rust `.eh_frame` and `.gcc_except_table` together occupy several megabytes, but the FFI deliberately keeps panic unwinding so it can catch internal panics and return an error instead of killing its host. An abort-only build is a different failure contract. Vive could lower its own errors without exceptions, but must still specify what happens when called Rust panics. Second, a broad C shared-library API is itself a set of link roots: unused-by-one-client exports cannot simply be deleted from a general-purpose FFI product. A custom statically linked consumer may permit stronger elimination than the published shared library. [FFI panic contract](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/lib.rs#L124-L147), [library formats](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/Cargo.toml#L14-L16), [example exported query entry points](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/query/exec.rs#L39-L70).

### Generic sharing is a real lead, with a specific competing control

Historical repeated-family analysis found 13,736 drop-glue bodies covering 3,542,527 executable bytes; stable sort families covered hundreds of thousands more. That is a code-growth hypothesis, not removable-byte accounting. Correct sharing must preserve representation, initialized fields, variant selection, destruction order, operation effects and unwind policy. [Family inventory](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L104).

Vive's controlled 64-layout fold experiment is more informative than a language-size slogan: the shared candidate used 1,896 bytes; tuned fully specialized Rust used 9,104; but tuned **shared Rust used 1,920**. The effect is principally the sharing policy, already implementable in Rust. The candidate does not yet demonstrate the corresponding database-level policy, and its synthetic affine descriptors do not prove flat dictionary size for arbitrary schemas. [Shared Rust control and limits](https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/14-size-optimization.md?plain=1#L54).

Recommended compiler policy: type-check a generic operation once; permit shared lowering only for representation- and operation-compatible instances; include descriptor bytes in cost; retain a shared fallback; specialize genuinely hot paths under a measured size budget. The budget must count glue, metadata and downstream duplication, not only the top-level function.

Do not blindly replace static dispatch with dynamic calls. A shared sort body may execute its comparator O(n log n) times; paying an extra indirect call there has a different effect from calling one erased plan operator once per batch. The placement of polymorphism matters more than declaring the entire language “monomorphized” or “dictionary based.”

## 3. Actual runtime and allocation pressure

### Dynamic plan trees already exist

Rust plans are boxed `dyn PlanNode` trees; the trait exposes asynchronous `init`, `start`, `next` and `close`, with a borrowed current value. Native plans require `Send` but not `Sync`; browser methods explicitly use non-`Send` async traits. [Plan lifecycle](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L16-L66).

This means “avoid monomorphization by using dynamic dispatch” is not a new architecture for the query engine. Vive should allow the same open interface, but make suspension state allocation visible. The source uses `async-trait`; eliminating per-call boxed futures or allowing caller/arena storage is a candidate optimization to measure, not an observed bottleneck. It must retain node-specific async state, move restrictions, cancellation and close behavior.

The worker boundary is already deliberately erased: `Start` is a boxed `FnOnce` returning a pinned boxed local future, and `Job::new<F,Fut>` builds the concrete task on its worker. Cross-thread construction and worker-local execution have different type requirements. Historical body-family duplication in `Job::new` therefore does not mean it is safe to move the future to another thread; sharing the wrapper must preserve that distinction. [Worker job representation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/workers/src/worker/shared.rs#L26-L84).

### Streaming is conditional on the operator

`DocStream` promises pull-driven work, but its default `VecStream` adapts an already materialized vector. Stopping pulls avoids new work only for a genuinely lazy source. `close()` is separately asynchronous because a drop cannot await deferred work. [Stream contract and eager fallback](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc_stream.rs#L8-L62).

`OrderByNode` buffers one equal-prefix group only when its input has a known ordered prefix. Otherwise `start()` consumes and clones every source document before stable sorting. Its `next()` clones the selected buffered document again. Query `Doc` contains `Vec<Option<serde_json::Value>>`, so this is more than copying a small fixed record. [Buffer and sort](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/orderby.rs#L298-L341), [document representation and deep clone](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc.rs#L13-L29), [clone implementation](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/doc.rs#L93-L101).

Useful language experiments are move-out iteration, a row view valid only until the next advance, batch-scoped borrowing, and request/plan arenas. None changes the algorithmic requirement that arbitrary unsorted ORDER BY may need all relevant rows. A compiler must not infer a global memory bound from a streaming interface alone. The existing stable ordering, including equal-key stability, is observable and must survive a data-layout change.

### Optional runtime roots must stay optional

Lens retains Wasmtime with async execution, runtime and Cranelift; its manifest explicitly excludes parallel compilation. The engine is lazily constructed and shared, so delaying initialization again cannot establish binary-size savings. Runtime initialization and retained code are different costs. [Lens features](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/Cargo.toml#L49-L57), [lazy engine](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/wasm/shared_engine.rs#L17-L55).

Vive should not embed a compiler or universal scheduler into every executable. However, retaining user-supplied Lens transformations is an application capability. Removing its JIT, replacing it with an interpreter, or moving compilation to a service requires a separate semantic/sandbox/availability comparison; it is not a free language optimization.

The current database and embedded-node manifests require HTTP-client functionality even when optional P2P is absent. Some of it serves remote embeddings and related APIs. A capability audit must therefore track all request paths and link roots rather than assuming “no P2P” means “no network stack.” [Database dependencies](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/Cargo.toml#L74-L100), [node dependencies](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-node/Cargo.toml#L51-L93).

## 4. Requirements this should place on Vive

| Requirement | Source pressure | First acceptance experiment |
| --- | --- | --- |
| Closed representation manifests at FFI boundaries | Rust `Vec`, trait objects and allocator internals are not a language-neutral interchange format | One plan request/result arena with offsets, explicit widths and ownership; call once per query |
| Owned recursive data plus explicit borrow lifetime | ASTs/plans own strings, children and schema references; a row borrow expires on advance | Parse/plan with request-scoped storage; compiler rejects a view escaping arena or next-call lifetime |
| First-class tagged alternatives | Filters, values, plan nodes and errors carry heterogeneous payloads | Preserve missing/null/numeric distinctions in serialized plan input |
| Separate local execution from thread transfer | Native `Send`/non-`Sync` plans and worker-local futures | Pass a plan job to Rust's scheduler without making every local value atomically shared |
| Visible suspension and cleanup costs | Async virtual methods and explicit async `close` | No hidden allocator/runtime for the synchronous planning kernel; separate async execution adapter |
| Shared generic bodies with bounded specialization | Historical drop/sort/task-wrapper duplication | Matched Rust shared, Vive shared and specialized variants on real plan data |
| Resolved optional capability roots | CLI default flags conceal transitive defaults; release variants differ | Artifact report explains every retained heavy runtime and target adapter |
| Profile-invariant semantics | Rust release explicitly checks overflow; query ordering has precise behavior | Same errors, overflow and ordering across Vive size/speed/debug profiles |
| Host-owned allocation and runtime | CLI sets allocator; libraries do not; Rust already owns worker and edge runtimes | Link a Vive static component without initializing a second reactor or imposing a process allocator |
| Build cost independent of application runtime | Compiler/plugin dependencies need not enter ordinary kernels | Measure cold checking/build separately from app start, and inspect linked roots |
| Inspectable cost diagnostics | Symbol prefixes are not causal costs; dictionaries and metadata count | Report artifacts, sections, dynamic dependencies, allocation count and peak live data separately |

These should be compiler/library capabilities, not special DefraDB syntax. The database is the stress test that reveals the contracts.

## 5. How to measure the first port without fooling ourselves

### Existing harnesses are useful, but their scopes differ

`benches/benches/planner.rs` constructs plans for a simple scan, indexed equality, indexed range and one nested join. Collections and query objects are prepared before timing, making it a useful starting point for pure planner cost. It does not include parsing, FFI marshaling, execution, cancellation or storage. [Planner cases](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/planner.rs#L97-L153).

`query_e2e` executes through `QueryRunner`, but despite an introductory reference to disk, its fixture explicitly uses `RegolithStore::in_memory`. It assigns throughput equal to corpus size even for LIMIT and offset queries. Those figures are corpus-normalized rates, not necessarily returned-row or scanned-row throughput. Reuse the cases, state their scope accurately, and record actual work counters separately. [Fixture and queries](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/query_e2e.rs#L57-L132).

`read_baseline` provides a closer server-path fixture: on-disk storage placed on the worker pool, a pooled executor and HTTP router, 1/4/16/64 readers, point/page shapes. It deliberately excludes network transport, signing and ACP. Reuse it for one layer of the experiment, not as a full deployment workload. [Fixture](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/read_baseline.rs#L1-L10), [pool/router construction](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/read_baseline.rs#L82-L150).

The allocation harness intentionally counts whole-process allocations in a single-thread runtime. Its results are an observed upper bound for the operation, not perfect attribution. The startup harness reopens a database repeatedly inside one process; this measures database recovery/open cost with whatever OS caches remain, not automatically fresh-process or cold-page-cache startup. [Allocation scope](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/allocs.rs#L7-L20), [startup loop](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/startup.rs#L89-L100), [repeated reopening](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/benches/benches/startup.rs#L145-L157).

### Required experiment matrix

1. **Pin capability contracts before builds.** Native local engine; native libp2p server; full server; desktop/mobile FFI; browser. Write exactly which schema, query, encryption, migration, ACP and transport features are included. Compare Go/Rust/Vive only in common supported cells.
2. **Measure pure planner and bridge separately.** Rust direct; Rust through the proposed ABI; Vive through that identical ABI. Include request packing, validation, output allocation and destruction. A direct Rust-to-Vive number without a bridge control confounds language and serialization costs.
3. **Exercise realistic plan shapes.** Tiny/large schemas, no/one/many indexes, compound predicates, OR fallback, JSON null/missing, range/order interactions, ties, nested joins, aggregates and invalid queries. Use the existing independent semantic tests as the oracle, not snapshots produced only by the new implementation.
4. **Execute plans through the unchanged Rust engine.** Verify result values/order/errors and then run the server-path workload. Measure planning time, end-to-end latency, tail latency, actual rows/index entries read, allocation count/bytes, peak live memory and process RSS separately.
5. **Measure the linked product.** A shadow mode containing both planners is appropriate for correctness, but not the final size claim. In the replacement build, prove the old planner path is unreachable/removed through normal link-root inspection. Count Vive bridge, dictionaries, metadata, libraries and required sidecars.
6. **Repeat on target classes.** At minimum native x86-64, native ARM64, and browser/Wasm. Keep CPU affinity, worker count, allocator, durability, dataset, feature roots and optimization/unwind policy constant inside each comparison. Treat unsupported cells as unrun; do not extrapolate.
7. **Report compile cost separately.** Clean build, incremental private edit, interface edit and generic-specialization change should expose wall time, CPU and peak build RSS. Current Rust release-fast is deliberately a different size/compile-time point, not a shipping control interchangeable with release.

Two accounting equations keep the first port honest:

`net bytes saved = old linked bytes actually removed - new Vive bytes - adapter/runtime/metadata bytes added`.

`new request time = unchanged work + input packing + foreign call + Vive planning + result adaptation`.

A function can be smaller while the program grows because both versions remain reachable. A planner can run faster while requests slow down because the ABI repeatedly serializes data. Conversely, a slower isolated planner may be acceptable if it substantially lowers deployment cost without violating end-to-end budgets. The user must see the measured tradeoff, not a composite score hiding it.

## Decision

Prioritize a small, pure plan-construction seam; explicit allocation/ownership and byte-span interop; representation-compatible generic sharing; and resolved artifact capability reports. Defer a new global scheduler, JIT, tracing collector or whole storage rewrite. Measure against equally structured Rust controls. The current evidence supports those experiments; it does not yet support a numeric target for whole-application savings.
