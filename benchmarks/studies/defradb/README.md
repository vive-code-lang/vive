# DefraDB historical studies

Run a registered row with `./benchmarks/bench study ID`. For example,
`./benchmarks/bench study defradb-rank-state --check-only`. The underlying
driver accepts `python3 benchmarks/studies/defradb/run.py STUDY`.
Use `--artifacts DIR` to retain the JSON report and native products.
`--check-only` executes the smallest real study. Its clock samples establish
that the measurement works and are too short to compare implementations.

| Study | Input and observation |
| --- | --- |
| `number-projection` | Runs the complete original Rust serde_json, Core reference and native export conversion-bit corpus. |
| `go-helpers` | Runs the original six connor package observations on `--go-repo DIR` at a19570c8 with a compatible Go toolchain, or reads their archive when the source is unavailable. |
| `compiler-exports` | Measures current `nativeC` emitted C and Clang object bytes for the original UTF-8 procedure. Add the frozen `--wide-genesis FILE`, `--compiler-before PATH` or Linux `--callgrind` for those separate inputs and metrics. |
| `document-blocks` | The four original native genesis, update, counter and delete fixtures check complete block bytes. A native clock measures natural-ID genesis on zero, one and two fields and one undersized output. |
| `foreign-ordering` | Five original Rust and generated C methods cover string inputs, ready words and fresh packing. The bounded subset has 260 independently checked original-string cases. |
| `compact-ordering` | Uses the current Rust exporter with the original scratch slots declared private. Runs the original three prepared-word comparisons and all 24 original distributions. Schema and order token preparation is outside the timed calls. |
| `linked-query` | Reads the linked-query test and Rust allocation receipts. Supply `--query-driver` and/or `--query-candidate` to exercise the saved linked JSONL drivers on 260 independently labeled string cases. |
| `kmeans-assign` | Runs the actual pinned assign closure, its original Rust cutoff control and checked scoped traversal. The five historical shapes include 4,095/4,096/4,097 points. Every winner is checked against independent squared distance. |
| `scoped-word-update` | Runs checked scoped traversal, serial Rust and serial C++ on 0, 16, 256 and 4,095 words through the original shared ABI. Linux reports linked entry sizes as well. |
| `direct-host` | Three original direct Rust host methods run the original 24 search/order shapes with dynamic inputs and an independent decision oracle. |
| `rank-state` and `filtered-prefix` | Compile the saved scalar and borrowed rank state, or original Rust cloned and streamed typed prefixes. Each records wall and process CPU. Prefix also counts allocation calls and requested bytes. Add `--callgrind` on Linux to count instructions within the marked helper region. |
| `planner-matrix` | Recalculate per-cell medians from 7,320 saved warm observations or 372 first-call observations with `--phase first`. On Linux, `--planner-products DIR` runs the original three release planner products and needs their `builds.json`. |
| `node-policy` | Inspect 12 saved five-arm summaries. A supplied `--node-manifest binaries.json` runs the original, scalar and native Rust node lifecycles and audit processes on Linux. |
| `public-graphql` | Compares every original valid-probe HTTP status and response body through the saved stock CLI, including the wide-index error and post-error query. |
| `natural-rest` | Runs configured and available batch fixtures on a supplied native port build or builds the original Linux journal adapter. Add `--go ELF` for the stock Go client directory/reopen fixture and `--rest-revision SHA` for a historical build. On other hosts the default reads the committed natural-ID corpus. |
| `doc-fifo-query` | Recreates 2,051 `SlowRows` and 2,051 indexed `FastRows` and executes all 12 original stored backward queries. The unindexed path deep-clones real Rust documents. Fresh servers use closed-store copies, three warm requests and an HTTP send-to-body-read clock. The default is the stock Rust product. Supply `--fifo-raw`, `--fifo-typed`, or `--fifo-window` for the corresponding saved release. |
| `doc-fifo-component` | Builds the original Rust and C++ FIFO controls with the actual pinned Rust `Doc` and serde_json 1.0.149. Deep-clone, bounded append, overflow discard, draining and final-value observation are inside the scan clock. A saved `--fifo-component PATH` additionally runs the historical composed and fused Vive arms. |
| `stored-reopen` | Run the original physical two-byte-prefix Regolith test on fresh public CLI processes, including update, stale-index removal, insertion and reopen. Supply a source-matched `--candidate PATH` for both cross-binary directions. |
| `stored-requests` | First and warm public HTTP requests over 65 persisted documents measure an offset/limit and a backward query with no page token. Returned IDs and cursor flags are checked. |
| `index-materialization` | Build the rank index on the 65 persisted documents. Compare the returned row and positive/zero `indexFetches` before and after creation and on a reopened process. Record request wall time, server CPU and closed store bytes. |
| `server-startup` | Launch a fresh public Rust process on an empty or one-document persisted Regolith store. Record time to the registered TCP readiness poll, ready RSS, process peak RSS and closed store bytes. |
| `linker-footprint` | Recomputes the original default versus ICF-safe ELF byte differences and reports the archived diagnostic-symbol family counts. |
| `counter-operand` | Checks a freshly compiled numeric-prototype scalar on all 2,169 original operand pairs and preserves the earlier native/Wasm profile sizes. `--counter-test PATH` runs the three original stored-document FFI tests on a saved Rust product. |
| `vector-suite` | Reconciles 255 passed and 16 ignored tests. `--vector-test PATH` runs two original non-ignored Rust tests on a saved vector test product. |
| `archived-artifacts` and `archived-upstream` | Recompute ELF executable section totals and preserve the upstream CLI/Wasm file sizes, planner and query cases, allocation counts, embedded DB-open, disk and per-workload RSS observations in their original units. |
| `live-artifacts` | Inspect a supplied or saved Linux ELF, its section bytes and direct dependencies. Optional `--go ELF`, `--wasm FILE` and `--install-root DIR` cover a supplied Go product, browser module, and installed regular-file inventory by top-level directory. |

The application commands accept `--original PATH` or `--fetch-products`.
The latter retrieves the saved Darwin arm64 or Linux x86-64 default-release
binary from the [original successful build](https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502542)
at `76e33a06a85d4e5108a59f2aac92070df70e51de` through authenticated
`gh`. `live-artifacts --fetch-products` selects the Linux ELF on either host.
Reuse downloads with `--product-cache DIR` or `DEFRA_PRODUCT_CACHE`.
When an Actions artifact expires, supply a retained matching product.
Generated-native studies use the existing Core tools in `--core DIR`.
Rust source studies use `--rust-repo DIR` containing that upstream commit.
The rank replay also needs the published scalar and borrowed revisions in
the Vive Git history. The source-backed commands need Clang and Rust. Scoped traversal additionally uses the existing Lean 4.19 compiler and built `Vive.ScopedTraversal` module. K-means takes the two pinned queue dependency sources from Cargo’s local registry or downloads them from the official crates.io archives.

The earlier Rust CLI at `53981f6b` and Go CLI at `a19570c8` have different
feature sets. Their saved ELF rows and the later `76e33a06` CLI are separate
measurements. Upstream embedded database open times differ from fresh
server launch to TCP acceptance. A physical index or stored request has a
different boundary from an isolated checked host or planner helper.
Matched complete Vive and DefraDB deployments remain unmeasured.
