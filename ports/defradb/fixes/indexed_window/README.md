# Indexed visible-row pagination correction

This is a separately tested upstream correction for Rust DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de`. It is not applied by the parity-port materializer or to the frozen query-policy benchmarks.

The top-level index scan received the logical SELECT limit and offset before later filtering and the final LimitNode. This returned one row for indexed public `limit:0`, consumed ordinary offsets twice, and could discard rows before permission filtering. `upstream.patch` gives the final LimitNode sole ownership of the ordinary visible-row window by requesting unbounded index candidates at offset0. Cursor-specific seek bounds remain in the existing cursor planner.

Prefix/range index scans already support streaming this unbounded candidate request. The final node stops pulling after enough visible rows. Exact/IN/OR scans may materialize more candidates; this correction claims no performance parity for those paths. It changes no codec, ordering rule, public zero-limit normalization, direct index API or child-index selection.

Apply to a clean checkout of the pinned Rust source:

```sh
git apply /path/to/indexed_window/upstream.patch
git apply /path/to/indexed_window/tests.patch
cargo +stable test --locked --offline --release -p db --test read -- --test-threads=1
```

The test patch adds one integration module and extends the existing CountingStore helper to observe live iterator release and actual seek keys. Its only dependency change is a direct cursor dev-dependency and the matching edge for the already-resolved package in Cargo.lock. The fixture uses real Regolith storage, QueryRunner and LocalDocumentACP.

The original production source compiled and failed both new functions at their first relevant assertions: indexed unlimited rows and the permission-visible page. The unchanged tests pass with the one-file candidate. They cover finite/unlimited/exhausted offsets, residual filters, permission-visible pagination, a real keyed backward seek, bounded key reads and iterator release. The entire read integration suite then passed: **70 passed, 0 failed, 1 ignored**. This includes existing index selectivity, limit pushdown, cursor seek and mid-plan close/error tests. The historical backend names in several limit tests all currently exercise Regolith.

Validation used Rust/Cargo1.99.1, the pinned lockfile, an owned target directory and a release build. No benchmark was rerun or relabeled. Raw source, command, stdout and stderr receipts are retained at `/root/code/vive-code-lang/.research-cache/defradb-order-validation/query-policy-work/window-correctness/`; the original test executable is `/tmp/vive-query-policy-c2be66d-20261026/window-correctness/baseline-read`.

The language-design implication is a library invariant: distinguish a logical result window from an optional physical candidate bound. One stage consumes the visible-row offset; ownership and borrowing support stream lifetime, while the planner library proves its rewrites.
