# Rust DefraDB ordering pilot

`ordering.vive` implements the whole `can_be_ordered_by_index` helper from Rust
DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de`. It is a Core library procedure,
not a complete executable or a port of the query engine. The
[candidate note](../../../docs/vive/research/defradb-substitution.md) explains
why this is the first substitution and which larger components follow.

The input is one owned word buffer:

```text
order_count, index_count,
order_count * (path_length, first_field_symbol, descending),
index_count * (field_symbol, descending)
```

Both sides use the same exact-name interner. Zero is a valid symbol. Nested
paths retain their full length; their first symbol alone cannot make them a
simple path. The procedure preserves its input owner and returns a word:
`0` rejects index ordering, `1` selects forward and `2` selects reverse.
A structural access failure takes the separate error exit.

The host interface is synchronous:

```c
bool vive_ordering(const uint64_t *words, size_t word_count, uint64_t *result);
```

The Rust caller retains ownership. The first Core export copies the input into
Core-owned storage and releases that copy before returning. Export generation
belongs to the Core workstream. The callable command is
`lake exe nativeC export ordering.vive can_be_ordered_by_index vive_ordering`;
it requires callable-export compiler commit
`686030fe99247086547a1313311142c062f7f9bc`, beyond the initial pilot commit.

From `core/`, the source/check/compiler entry points for this pilot are:

```sh
lake build
lake exe vive check bench/defradb-ordering/ordering.vive
lake exe nativeC export bench/defradb-ordering/ordering.vive can_be_ordered_by_index vive_ordering > /tmp/ordering.c
clang -O3 -std=c11 -fPIC -shared -pthread -Iruntime /tmp/ordering.c runtime/runtime.c -o /tmp/ordering.so
```

The final command is for Linux; use `-dynamiclib` in place of `-fPIC -shared`
on macOS. This procedure is a library entry with arguments, so `vive run` is
not its host adapter. Surface can start by emitting the same Core source and
calling this export from the existing Rust planner.

## Checks and timings

Generate the independent semantic corpus with the DefraDB workstream's
`ordering-oracle/check.py --cases cases.jsonl` at its published revision. Then:

```sh
python3 core/bench/defradb-ordering/check.py \
  --rust-repo .research-cache/defradb-rust-substitution \
  --corpus /path/to/cases.jsonl \
  --library /path/to/libvive_ordering.so \
  --output /path/to/ordering-result.json
```

The runner extracts the unchanged Rust helper from the exact source commit,
builds it with a packed-input Rust control, and checks every corpus case against
the expected result. With a candidate library, it also checks the Core result
and that the input buffer remains unchanged. Omitting `--library` runs only the
Rust controls and produces no timings or claims about Core.
Four truncated-buffer cases check the distinct error status and untouched
result sentinel; concurrent calls check that separate invocations agree.

With a library, repeated timing samples cover 1, 2, 4, 16 and 64 fields, each
with forward, reverse, first-field rejection and last-field rejection. Method
order rotates between repeats. The five reported methods are direct Rust,
packed-input Rust, packed-input Vive, packing alone, and packing plus Vive.
The packing-inclusive path rebuilds the exact-name symbol map on each call.
These are synthetic helper workloads, not planner-derived application traces.
Retain that distinction when comparing them with later real-planner timings.

`harness.rs` is a template: the runner inserts the exact upstream helper at
`__RUST_HELPER__`. It must not be compiled on its own. Generated source, binaries
and results belong outside Git until a reviewed measurement is intentionally
retained. Record the Core source revision, export build command/compiler and
flags alongside the result; the runner only records its own Rust build.

The [isolated Rust adapter and planner tests](integration/README.md) now pass
with the replacement enabled. They verify typed scan parameters and fetched
ordering, beyond an explain string or helper call counter. The test fetcher
simulates physical index ordering; this does not establish storage-engine or
database-server performance.

## First native measurement

The [Mac result](results/native-macos.json) passes all 251,199 corpus cases,
four truncated-buffer/error-sentinel cases and 128 concurrent calls. The 500
timing rows contain five repeats of each method for 20 synthetic workloads.
Both compilers use optimization level 3. The generated C uses the ordinary
unobserved runtime; its input allocation and copy are included in each call.

Median nanoseconds per invocation for the forward workloads:

| Fields | Direct Rust | Prepacked Rust | Prepacked Vive | Packing alone | Packing + Vive |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 7.8 | 5.9 | 80 | 340 | 509 |
| 4 | 23 | 12 | 92 | 915 | 1,049 |
| 16 | 71 | 38 | 131 | 2,914 | 3,475 |
| 64 | 246 | 131 | 369 | 8,432 | 9,616 |

Each median is `median(elapsed_ns / iterations)` over five rows with identical
field count, workload kind and method. All repeats and rejection cases remain
in the JSON. This was a shared Mac, without CPU affinity or frequency control;
some five-sample max/min ratios exceed 2. These are exploratory timings, not
stable performance ratios. Do not subtract independently sampled medians to
estimate allocation or FFI cost. The packed Rust control can inline, while
Vive is called through a dynamically loaded function pointer.

The useful first finding is that rebuilding the symbol map on every call is
expensive relative to this tiny helper. Reusing packed schema identities and
moving a larger eligibility/scoring decision across the interface are the
next experiments. These measurements establish neither a database speedup nor
a deployment-size result. Cold compiler timing and retained code-size
comparison remain unmeasured for this native pilot.
