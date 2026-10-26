# Rust query-crate substitution

The DefraDB workstream supplied this prototype patch and validation records.
It applies to `sourcenetwork/defradb.rs` at
`76e33a06a85d4e5108a59f2aac92070df70e51de`. The native export is from Vive
`686030fe99247086547a1313311142c062f7f9bc`; the Core input is the unchanged
`ordering.vive` introduced at `2283d68ba2b7ec0e55b48ce092a4e9e0392172bc`.

The patch replaces the public `can_be_ordered_by_index` body with a native
call. There is no Rust fallback. The adapter interns exact field names and
packs path lengths and direction bits; it makes no index-ordering decision.
Original Rust objects stay alive throughout the call, and Core copies their
packed representation into its own storage.

The retained results record:

- [251,199 original-string cases](substituted-query-result.json) through the
  actual linked query crate, with zero mismatches.
- [97 planner-module tests](planner-result.json), including native-call
  coverage from root and child planning, typed scan parameters, direction,
  limits/offsets and execution order.
- [500 Linux helper timing samples](../results/native-linux.json) on a Xeon
  Platinum 8573C, pinned to CPU 95, with Clang 18.1.3 and Rust 1.99.1.

The test fetcher simulates physical index ordering. Root execution verifies
ordering without an order node; child execution verifies actual fetch
parameters but does not establish child sort elision. This is a real planner
substitution experiment, not a storage-engine or database-server benchmark.
The workstream subsequently reported all 652 query-crate unit tests passing;
the compact retained planner record covers the 97-test run.

## Reproduce on Linux

Use a separate checkout at the exact Rust revision. Do not apply this patch to
an unrelated or active development checkout. Generate the shared library from
the Core revision above, following the [pilot commands](../README.md), naming
it `libvive_ordering.so`. Generate `cases.jsonl` with the independent
`docs/vive/research/defradb-2026-10-25/ordering-oracle/check.py --cases` tool.
Set `ARTIFACT_DIR` to the absolute library directory and `CASES` to the absolute
corpus path. From the patched Rust checkout:

```sh
RUSTFLAGS="-L native=$ARTIFACT_DIR -C link-arg=-Wl,-rpath,$ARTIFACT_DIR" cargo +stable test --locked --profile super-dev -p query --lib planner:: -- --test-threads=16
RUSTFLAGS="-L native=$ARTIFACT_DIR -C link-arg=-Wl,-rpath,$ARTIFACT_DIR" cargo +stable build --locked --profile super-dev -p query --example ordering_pilot
python3 /path/to/integration/check_real_query.py --implementation vive --driver target/super-dev/examples/ordering_pilot --cases "$CASES" --report substituted-query-result.json
```

Use the recorded Rust toolchain for a matched rerun; `+stable` follows the
machine's installed stable alias. The patch changes no lockfile. The shared
pilot harness supplies the timing path; the JSONL query driver is validation
I/O and must not be timed as the helper.

At 16 matching fields, Linux median times were 34.7 ns for direct Rust,
78.4 ns for prepacked Vive including its copy, 1,108 ns for packing alone,
and 1,202 ns for packing plus Vive. These are per-call medians from five
100,000-iteration samples. Keep workload shapes separate and retain the raw
repetitions. This initial boundary loses to direct Rust: the next experiment
should reuse field identities or move a larger planner decision across the
interface, without changing ordering semantics.
