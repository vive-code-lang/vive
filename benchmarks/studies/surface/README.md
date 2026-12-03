# Surface performance studies

To measure the cost of changing source, start with a provider edit. To measure the resulting native program, choose a checksum or ordering workload. For a single exported call on a recorded media corpus, use `./benchmarks/bench run surface-av1-header` in the [native suite](../../README.md).

Run the commands below from the repository root after [building the compiler](../../../core/README.md#try-it). The native comparisons use the host Clang, clang++ and rustc. Choose a new output directory for each run. `./benchmarks/bench study --area surface` lists the registered drivers, including the separate [KV authoring trial](../kv_authoring/README.md).

## Measure a provider-backed edit

```sh
./benchmarks/bench study surface-provider-edits -- --artifacts /tmp/vive-ticket-edits
```

The driver copies a ticket client and its provider, inspects the selected procedure, applies a literal edit and checks the complete edited source. Each treatment starts a fresh editor process. The comparison varies the recheck (checked declaration or source bytes) and the query engine (interpreted or compiled). Each process makes four provider captures. The JSON on stdout separates Lake setup, editor wall time in nanoseconds, editor CPU time in seconds and the individual captures. The three treatments must produce identical client bytes. [Edit observer](../../../surface/authoring/provider-edits/child.py)

Use `--full` to include the file client and three alternating rounds, or `--rounds N` to choose the repetition count. Set `VIVE_BENCH_CHECKOUT` to another complete checkout to run its provider and editor. Compare the reported revisions and preparation status before interpreting the timings. The [original Xeon report](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/provider-edit-defaults.json.gz) includes cold setup and prepared runs.

## Compare whole-message CRC32

```sh
./benchmarks/bench study surface-crc32 -- --out /tmp/vive-surface-crc
```

The [driver](crc32/compare.py) builds the native CRC controls, emits a Surface export and measures the same three input sizes with the IEEE initial and final XOR. An independent bitwise oracle checks the result. The printed values and the per-case JSON report nanoseconds per byte. Compare `surface` with `surface-scalar` to isolate the derived-folds optimization on the same source. Compare `surface-stdlib` with `surface-native` to change the provider behind the same client.

To try another implementation, pass the source path after `--`, with `--entry` and `--provider` if needed. Reuse the original control binaries with `--built /tmp/vive-surface-crc/controls` and a fresh `--out` on the same host. [CRC fixture and contract](../../../surface/tests/algorithms/crc32/README.md)

## Time decisions over existing host records

```sh
./benchmarks/bench study surface-ordering-decisions -- --out /tmp/vive-ordering
```

The driver qualifies the accessor, direct-field and captured-field bindings against 36 decisions. The Rust client constructs the inputs before the timer and repeats the 36 calls 40,000 times per process. The driver shuffles process order, checks the witnesses, discards the first block and saves 19 samples per binding in `samples.json`. The reported median is in nanoseconds per decision. Pass the generated reviewed-tuple directories as positional arguments to reuse the qualified inputs and bindings. [Timed loop](ordering_clock/clock.rs) · [Dynamic getter checks](../../../surface/tests/host-fields/captures/README.md)

## Other questions

- For import invalidation and fresh versus persistent compiler requests, run the [module-graph driver](module_graph/README.md).
- For the pinned comparison of full LTO on a published library and its C client, see [native export groups](native_groups_lto/README.md). For paired Surface and Core programs, see the [Surface lift](../core/surface_lift/README.md).
- For the earlier CLI, see [startup measurements](../../results/2026-11-13-surface-cli-startup/README.md) and the [frontend cutover](../core/surface_frontend_cutover/README.md). The [declaration snapshot](declarations/README.md) and [artifact-size drivers](artifacts/README.md) rebuild pinned historical issuers.
- To find an older observation, search `./benchmarks/bench coverage QUERY --details`. The [coverage registry](../../coverage/surface.json), [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/surface/README.md) and [frozen launcher](../../README.md#historical-performance-evidence) identify the original inputs and toolchains.
