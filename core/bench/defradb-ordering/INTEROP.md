# Borrowed ordering experiment

Start with [direct Rust host data](#direct-rust-host-data) to see how the port borrows planner fields. The earlier sections follow the prepared-token experiment from its representation to its recorded timings. [Packed-input pilot](README.md) · [Current port](https://github.com/vive-code-lang/defradb)

The first pilot spends most of its time rebuilding a name map and packed
buffer, then copying that buffer into Core-owned memory. This iteration moves
exact-name IDs to prepared schema/query data and evaluates two read-only token
slices. The original pilot and its measurements remain separate controls.

## Representation

A field token is `(symbol_id << 2) | (non_simple_path << 1) | descending`.
Index tokens always have `non_simple_path = 0`. A schema-local table assigns
distinct IDs to exact index field names. Query preparation looks up its first
path component; missing names use a reserved ID outside the schema's assigned
range. Empty and nested paths set the non-simple bit. No case folding, Unicode
normalization, dotted-name splitting or duplicate removal is performed.

Preparation does not test whether an index supplies the requested ordering.
Core rejects an empty ordering or a longer ordering than index. It XORs the
first token pair: only zero (forward) and one (reverse) are valid. Every remaining
pair must have that same XOR. Distinct IDs differ above the two flag bits;
non-simple paths differ in the path flag. Neither can be mistaken for a
direction-only difference. Mixed relative directions terminate early.

Two independent input slices avoid concatenating the query with each index.
The requested native boundary is:

```c
bool vive_ordering_borrowed(const uint64_t *order, size_t order_count,
                            const uint64_t *index, size_t index_count,
                            uint64_t *result);
```

Both slices may overlap. The caller keeps them valid and immutable until the
synchronous call returns; result storage is valid and disjoint. The compiler
must admit a read-only borrow explicitly, with no write, free, ownership
conversion or escape. Casting these pointers to mutable owned storage is not
an implementation of that contract.

## Lifetimes and comparison

DefraDB's planner is recreated per query. Prepared schema data therefore must
follow the actual immutable schema snapshot, not a planner-global cache or a
version ID that can outlive index changes. The independent Rust integration
work owns and checks that lifetime decision.

`borrowed.py` builds the unchanged upstream Rust helper plus three prepared
decision paths: compact Rust, compact Rust through the same C ABI, and the
borrowed Core export. It separately measures query preparation with schema
reuse and full preparation. All methods use the same semantic inputs; the
Rust controls do not call Core and no adapter computes the ordering result.

The workload set contains forward, reverse, first/last-name rejection and
mixed-relative-direction cases at 1, 2, 4, 16 and 64 fields. The impossible
one-field mixed-direction case is omitted, giving 24 workload shapes.
Method order rotates across repeats. Raw per-call denominators are retained.

The fresh-call and prepared-call results answer different questions. A win
with prepared inputs does not establish that first-query setup is free, nor
that whole database throughput improved. Small wins require longer sample
blocks and repeat stability. Static linking or cross-language optimization,
if measured, must be reported separately from dynamic-library calls.

The initial compact algorithm passed all 251,199 cases through the existing
copy-in export on macOS. Borrowed code generation, its independent native
checks and performance measurements are still in progress.

The larger acceptance target is a seamless incremental Rust port: normal
agent-written Vive should operate on host data without caller-visible packing
or cache changes, match or beat Rust, and retain its checked safety properties.
Prepared token measurements are an intermediate compiler/ABI experiment, not
completion of that target. Direct typed Rust integration must avoid depending
on private Rust layouts or introducing per-field callback overhead.

## Compact Rust export

The compact fixture lends a retained word buffer to the native worker as a Rust slice. The ordinary Core checker validates the loop, helper calls and both exits. The Rust ABI admits read-only uses and scalar outputs. It requires a 64-bit target. The semantic checks cover nested loops, short slices, wrapping arithmetic, divergent control flow and a refused write through the borrow.

The retained 251,199-case compact comparison and timing samples record the renderer and toolchains used for those measurements. [Measured renderer](https://github.com/vive-code-lang/vive/blob/e37fc17951b2129f77b4fa42d79a3aeb6afb125e/core/bench/defradb-ordering/RustProbe.lean)

```sh
python3 core/bench/defradb-ordering/rust_export_check.py
python3 core/bench/defradb-ordering/rust_export_bench.py \
  --rust-repo .research-cache/defradb-rust-substitution \
  --output .research-cache/vive-defradb-port/rust-module.json
```

These commands require the Core Lean toolchain and Rust on `PATH`. The timing
runner compares the unchanged upstream Rust helper, compact Rust and generated
Vive in one Rust binary, with method dispatch outside each timing loop. All
name/token preparation is excluded. This measures code generation on prepared
inputs, not direct access to the original Rust strings. For checked operations on the original fields, see [direct Rust host data](#direct-rust-host-data).

The macOS capture in `results/rust-module-macos.json` contains 504 raw samples
(24 shapes, three methods, seven repeats, two million calls per sample).
Forward medians in nanoseconds per call were:

| Fields | Original Rust/string data | Compact Rust/prepared data | Vive Rust module/prepared data |
| --- | ---: | ---: | ---: |
| 1 | 7.05 | 1.33 | 1.96 |
| 4 | 23.92 | 4.06 | 4.46 |
| 16 | 83.06 | 12.58 | 18.10 |
| 64 | 382.90 | 60.50 | 113.19 |

This was an unpinned development-machine run. The original helper uses strings;
the other two paths use precomputed tokens, so those columns cannot establish
a language speedup. Against the matched compact Rust control, the generated
module remains slower on these forward cases. The [direct host integration](integration/direct/README.md) records its own correctness checks and first-call allocation counts.

## Direct Rust host data

The byte-exact `host.vive` fixture remains the input to pinned Surface admission and token comparisons. The current port and its benchmarks use `ports/defradb/index_order_prefix/ordering.vive`. It declares borrowed fields on `OrderBy` and `IndexDescription` and makes the ordering decision in Core. The shared checker resolves projections, verifies operands and tracks both exits. The native C worker consumes the optimized graph. Its Rust interface borrows the input and decodes the status and output words. DefraDB implements its accessors directly on the original objects. Strings and slices remain borrowed throughout the call.

The direct Rust ABI admits words, booleans, immutable records, slices and strings. A checked `get` follows its refusal edge unless the optimizer establishes the index is in range. Scalar and host operations can call ordinary acyclic helpers. Rust checks the lifetimes and memory safety of the generated code and provider bindings. Getter purity is not checked: safe Rust can mutate interior state through a
shared reference. The supplied DefraDB bindings are direct field projections;
the compiler does not establish this property for arbitrary host code.
There is no new Lean proof of native correspondence or general Rust ABI layout.

From the repository root, export the bundled [ordering worker](host.vive).

```sh
cd core
lake build nativeC
tools/rust_host.py export bench/defradb-ordering/host.vive ordering_host > generated.rs
```

If the pinned Lean distribution's bundled linker produces an executable that
macOS rejects, build with `LEAN_CC=/usr/bin/clang` and put the Lean
distribution's `lib` directory on `LIBRARY_PATH`. This uses the system linker;
it does not change the generated Rust or its runtime dependencies.

Implement its `Host` trait for the existing Rust types and call
`evaluate::<YourHost>(order, index)`. Match `Ok(0)` for an unsuitable index,
`Ok(1)` for forward and `Ok(2)` for reverse. A refused call returns
`Err(code)`. The host supplies the fields that Vive compares.

Use a Rust raw identifier such as `r#type` for a keyword. Names Rust
cannot spell receive an encoding. Accessors with colliding lowercase
names encode the record and field separately. Ordinary names keep their
spelling. The generated trait lists every accessor the caller must implement.

[Host comparison](host_check.py) builds Rust bindings directly from the
[order and key procedures](host_order.vive) and [member map](members.txt),
adapted from [DefraDB’s index-order prefix](https://github.com/vive-code-lang/defradb/tree/2003d646972e561ca0f04167f3d849affe341455/ports/defradb/index_order_prefix).
It runs the [original-name corpus](README.md#checks-and-timings) against local
structural fixtures. From `core/`, using the same checkout and corpus, run

```sh
python3 bench/defradb-ordering/host_check.py --rust-repo "$DEFRADB_REPO" \
  --corpus "$out/cases.jsonl" --output "$out/ordering-host.json"
```

`host_admission_check.py` exercises type, bounds-edge, write and borrow-escape
rejections. Actual query-crate integration and root/child planner measurements
are maintained separately by the DefraDB workstream. Prepared-input timing
above does not measure this direct-host path.

Independent renderer review compared 76 admitted control-flow programs with a
separate interpreter on 2,736 inputs, including word wraparound. Another 84
programs were rejected by the documented loop-layout restrictions. Failed
reads preserve an existing destination value. Keyword, punctuation, case and
record/field name collisions have compilation and execution coverage. These
checks supplement the typed instruction checker; they are not a proof of
native correspondence.
