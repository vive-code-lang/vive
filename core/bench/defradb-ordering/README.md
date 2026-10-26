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

The planned host interface is synchronous:

```c
bool vive_ordering(const uint64_t *words, size_t word_count, uint64_t *result);
```

The Rust caller retains ownership. Core's export must enforce the read-only
boundary or copy into Core-owned storage. The procedure's current use of an
ordinary owner is not permission to alias and mutate a Rust shared borrow.
Export generation belongs to the Core workstream.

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

Real integration still needs the isolated Rust adapter and root/child planner
tests. Verify typed scan parameters and fetched ordering, not merely an
explain string or helper call counter. A microbenchmark or independent oracle
does not establish that the database executed the replacement.
