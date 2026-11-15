# DefraDB historical studies

This guide includes retained study recipes. Run `./benchmarks/bench study` for the current maintained selectors. For an older selector, search `./benchmarks/bench coverage QUERY --details` and use the direct driver or the [frozen benchmark checkout](../../README.md#historical-performance-evidence). Historical commands and results below describe their original study boundaries.

Run `python3 benchmarks/studies/defradb/run.py workspace-ordering --core core --samples 12 --calls 200000 --workspace-go` to compare fresh and reused private snapshots. C++, Rust and Vive use one native caller. The optional Go control uses its own native caller and checks the same four decisions.

The `direct-host` study measures ordinary and schema-qualified text equality, prepared field IDs and query binding plus comparison separately. It includes long names and checks the Rust controls and Vive implementations against the original-string corpus.

For complete query planning, copy [plan_ordering.rs](plan_ordering.rs) and [plan_ordering_alloc.rs](plan_ordering_alloc.rs) into `crates/query/examples/` in each isolated Rust checkout. Build both with `cargo build --release --locked -p query --example plan_ordering --example plan_ordering_alloc`. Pass the resulting binaries to the study.

```sh
python3 benchmarks/studies/defradb/run.py ordering-plans \
  --plan-drivers before/plan_ordering after/plan_ordering \
  --plan-allocation-drivers before/plan_ordering_alloc after/plan_ordering_alloc \
  --samples 16 --calls 1000
```

The cold clock includes construction and one plan. The pair clock includes construction and two plans, exposing the cost of preparing a schema on reuse. The warm clock reuses a prepared planner. The optional allocation executables count allocations and bytes across exactly the same operations, separately from the latency measurements. The study covers indexed and ordinary scans and checks the selected index.

The durable patch study runs the live Vive, Go and Rust REST servers on the same Linux filesystem. It patches the same natural document over loopback and reopens each server after a process kill. The Go build enables Badger's synchronous writes through a source overlay. Rust uses immediate durability. The study also times ordinary and grouped writes through Vive's framed journal client. Build the stock Rust server with its release profile before timing. The natural-document fixture pins Go at `a19570c8200a4e4d98fb572183157e828379cb98` and Rust at `76e33a06a85d4e5108a59f2aac92070df70e51de`.

```sh
(cd /path/to/pinned-rust-checkout && cargo build --locked --release -p cli --bin defra)
./benchmarks/bench study defradb-natural-rest -- --rest-build /path/to/vive-rest-build \
  --patch-baselines /path/to/pinned-go-checkout /path/to/pinned-rust-checkout/target/release/defra \
  --samples 6 --calls 64 --artifacts /tmp/vive-durable-patches
```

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
| `direct-host-observers` | Builds the actual patched Rust76 query crate, runs its four first-call and 40,000-call allocator windows, and measures the three fat-LTO helper symbols under each original inline policy. The default runs the original public `nativeRust` entry at `2a9bd21` with Lean 4.19. Supply `--rust-repo` and a reusable `--ordering-target` or `CARGO_TARGET_DIR`. Pass `--core` to compare a different built issuer, or `--ordering-emission DIR` to reuse the generated module and recorded issuer from a previous run on a host without Lean. The historical Rust version is 1.99.1. |
| `rank-state` and `filtered-prefix` | Compile the saved scalar and borrowed rank state, or original Rust cloned and streamed typed prefixes. Each records wall and process CPU. Prefix also counts allocation calls and requested bytes. Add `--callgrind` on Linux to count instructions within the marked helper region. |
| `planner-matrix` | Recalculate per-cell medians from 7,320 saved warm observations or 372 first-call observations with `--phase first`. On Linux, `--planner-products DIR` runs the original three release planner products and needs their `builds.json`. |
| `node-policy` | Inspect 12 saved five-arm summaries. A supplied `--node-manifest binaries.json` runs the original, scalar and native Rust node lifecycles and audit processes on Linux. |
| `public-graphql` | Compares every original valid-probe HTTP status and response body through the saved stock CLI, including the wide-index error and post-error query. |
| `natural-rest` | Runs configured and available batch fixtures on a supplied native port build or builds the original Linux journal adapter. Add `--go ELF` for the stock Go client directory/reopen fixture and `--rest-revision SHA` for a historical build. On other hosts the default reads the committed natural-ID corpus. |
| `doc-fifo-query` | Recreates 2,051 `SlowRows` and 2,051 indexed `FastRows` and executes all 12 original stored backward queries. The unindexed path deep-clones real Rust documents. Fresh servers use closed-store copies, three warm requests and an HTTP send-to-body-read clock. The stock Rust product runs alone by default. Supply the rebuilt `--fifo-products DIR` to run all four matched releases and compute paired request-time ratios. |
| `doc-fifo-component` | Builds the original Rust and C++ FIFO controls with the actual pinned Rust `Doc` and serde_json 1.0.149. Deep-clone, bounded append, overflow discard, draining and final-value observation are inside the scan clock. The rebuilt `--fifo-products DIR` adds the historical composed and fused Vive arms. Linux `--callgrind` counts scan instructions at width 65. |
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

## Rebuild the four cloned-document arms

Use a Linux x86-64 build host with Lean 4.19.0, Clang 18, Rust and Cargo 1.99.1 for the application, Rust and Cargo 1.88.0 for the standalone scan, the usual Rust76 system dependencies, and a checkout of the pinned upstream database. The emitter reads two revisions from the public Vive Git history. The release build uses upstream's locked default profile with LTO, one codegen unit and stripping. Native application queue methods use Clang `-O2`. The separate component uses the original `-O3 -march=x86-64-v3` native objects and Rust target CPU.

```sh
export DEFRA_RUST_REPO=/path/to/defradb.rs
export DEFRA_COMPONENT_TOOLCHAIN=/path/to/rust-1.88.0/bin
export VIVE_FIFO_WORK=/tmp/vive-defradb-fifo
python3 benchmarks/studies/defradb/fifo_build.py fetch --work "$VIVE_FIFO_WORK"
python3 benchmarks/studies/defradb/fifo_build.py all --work "$VIVE_FIFO_WORK" --jobs 16
export DEFRA_FIFO_PRODUCTS="$VIVE_FIFO_WORK/products"
python3 benchmarks/studies/defradb/run.py doc-fifo-query --samples 4 --calls 3
python3 benchmarks/studies/defradb/run.py doc-fifo-component --samples 4 --calls 8 --callgrind
```

The fetch step primes the application and component lockfiles. A host with both Cargo caches can start at `all`. Use `--lean`, `--cc`, `--cxx`, `--rustc`, `--cargo` or `--cargo-home` for tools installed outside the current environment. Emission can run separately on a developer host using `fifo_build.py emit`. On the Linux build host, pass the resulting `native-source` directory to `all --native-source DIR`. To repeat the original Linux CPU placement, launch the client with `taskset -c CLIENT_CPU` and pass `--fifo-server-cpu SERVER_CPU` on a different physical core. Each application has a build receipt and each bounded replay accepts `--artifacts DIR` for server logs, verified row counts, per-request clocks and instruction profiles. The HTTP replay rotates the twelve cells and uses the original four balanced arm orders. For the original scan calibration and twelve-block schedule, run `python3 benchmarks/studies/defradb/fifo_source/component/measure.py --exe "$DEFRA_FIFO_PRODUCTS/cursor-window-component" --out /tmp/defra-fifo-scan --cpu 32` on Linux. The four-arm HTTP and scan studies use separate timing boundaries. [Retained sources and provenance](fifo_source/README.md)


### Reuse the linked query controls

Keep the output of the first source build in an artifact directory. The ordering observer can execute that directory’s Rust `GlobalAlloc` example, run all three native codegen probes and measure each exported body again with the platform symbol tool. Its three probes retain the ten original input cases. If the source build used an external `--ordering-target`, pass the same target with `--ordering-products`.

```sh
./benchmarks/bench study defradb-direct-host-observers -- --artifacts "$work/ordering"
./benchmarks/bench study defradb-direct-host-observers -- --ordering-products "$work/ordering" \
  --artifacts "$work/ordering-observed"
./benchmarks/bench study defradb-doc-fifo-component -- --artifacts "$work/doc-fifo"
./benchmarks/bench study defradb-doc-fifo-component -- \
  --fifo-controls "$work/doc-fifo/target/release/cursor-window-component" \
  --artifacts "$work/doc-fifo-observed"
```

The FIFO control executable takes the original pinned Rust `Doc` through both Rust and C++ queues. Each replay verifies boundary counts and scans 4,096 owned documents at four widths. A full `--fifo-products` directory or a four-role `--fifo-component` also runs the checked composed and window treatments. The prepared Xeon commands took 0.211–0.223 s for the allocation and symbol observations and 0.248–0.251 s for the FIFO controls. Their source builds took 290.319 s and 69.949 s. The query-node and complete server studies have separate inputs and products. [Measured source and prepared runs](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/defradb/prepared-query-products.json.gz).
