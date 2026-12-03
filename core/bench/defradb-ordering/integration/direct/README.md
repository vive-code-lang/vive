# Historical direct Rust host integration

This patch records the standalone Rust control measured below. For the current port, run [the DefraDB installer](https://github.com/vive-code-lang/defradb). It generates the C workers, installs their Rust bindings and configures Cargo.

The historical patch targets `sourcenetwork/defradb.rs` at
`76e33a06a85d4e5108a59f2aac92070df70e51de`. It replaces the public ordering
helper with the Rust module compiled from the port’s `index_order_prefix/ordering.vive`. Existing root and
child planner calls remain intact. There is no fallback, caller-side packing,
name-ID map, schema cache or foreign-function call.

Both the public Rust helper and the adapter carry `#[inline(always)]`; the
generic generated evaluator already has it. This preserves visibility across
the binding chain and avoids an out-of-line adapter in hot callers.

The patch includes the host field bindings, existing planner/fetch fixtures,
an original-string corpus driver and a counting-allocator probe. It intentionally
omits generated Rust. From the original run’s pinned Vive `core/` checkout, generate that source into
the isolated Rust checkout after applying the patch:

```sh
lake build nativeRust
.lake/build/bin/nativeRust export \
  ../ports/defradb/index_order_prefix/ordering.vive ordering_host \
  > "$RUST_CHECKOUT/crates/query/src/planner/index_selection/ordering_host_generated.rs"
```

Use an owned `.research-cache/` checkout, not an adjacent development repository.
Run the query crate's tests and its added examples in the pinned workspace with
its declared toolchain and features. The generated code is linked into the
actual query crate; the binding functions expose borrowed fields and contain
no ordering policy.

`correctness.json` records the independently tested candidate: all 251,199
original-name cases, 18 NUL/Unicode/long-prefix cases, and 652 query unit tests
passed. `allocation.json` records zero Rust `GlobalAlloc` method attempts for
first calls across four outcomes and 40,000 repeated public helper calls.
These checks cover the actual substituted helper and existing planner flow;
they do not establish full database parity or storage-engine throughput.

The correctness snapshot used the generated module supplied in MsgBoard 310.
The later compiler fixes reject oversized index literals and undeclared host
types; they do not change this valid program's operations. Performance evidence
is separate and must name the generated candidate and exact workload measured.

The updated patch adds tied-key and source-traversal checks and the actual
planner benchmark driver. [Measured results](../../results/direct-host-linux/RESULTS.md)
retain baseline and explicitly inlined controls, first-plan scope, raw paired
samples and unresolved performance limits.
