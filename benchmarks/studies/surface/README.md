# Surface performance studies

Compare full LTO with stock native compilation for two real Surface export groups. The Linux study measures build time, first use, steady work and the complete deployed bundles. [Native export-group study](native_groups_lto/README.md)

This guide includes retained study recipes. Run `./benchmarks/bench study` for the current maintained selectors. For an older selector, search `./benchmarks/bench coverage QUERY --details` and use the direct driver or the [frozen benchmark checkout](../../README.md#historical-performance-evidence). Historical commands and results below describe their original study boundaries.

Use `./benchmarks/bench run surface-av1-header` for a native comparison. The runner lowers the original Surface client once and passes the same Core to both compiler revisions. All four arms check all 4,381 historical AV1 headers before timing calls through the same pointer ABI. The C++ and Rust implementations also run the original host-alias controls in `surface-av1`.

Use `./benchmarks/bench study ID` for compiler, artifact and authoring measurements. The [coverage registry](../../coverage/surface.json) links each ID to its original workload and evidence. The underlying receiver prints JSON and can retain its intermediate inputs and outputs.

```sh
python3 benchmarks/studies/surface/run.py frontend --rounds 3
python3 benchmarks/studies/surface/run.py av1 --artifacts /tmp/vive-av1-study
python3 benchmarks/studies/surface/run.py protocol --protocol operation-context
```

Build the normal tools with `lake build vive surfaceCompiler declarations nativeC` in `core/` before running a provider or artifact study. The token studies use the two encodings in `surface/authoring/requirements.txt`. Install those requirements in the Python environment running the suite. The first tokenizer lookup fills tiktoken's normal encoding cache. Agent receipt replay uses only the Python standard library.

The `surface-provider` default compares the interpreted and compiled provider queries on the original nested word-writeback client. Each process queries the provider, emits and checks the Core export, compiles the generated C object and inspects the source edit. `--full` includes the original discarded two-owner client and three alternating rounds. With Core tools ready, the pair took 3.094 s and the full twelve captures took 16.293 s. All emitted Core, C and object bytes matched the prior complete run. A fresh Core cache raised that original command to 511.746 s. The report records provider preparation separately from the paired stages. [Source, setup and capture measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/provider-capture-defaults.json.gz).

The `surface-provider-edits` default runs one ticket edit through all three original capture and recheck treatments. Use `--full` for the ticket and physical-file edits over three alternating rounds, or `--rounds N` to choose the repetition count. The report separates Lake preparation for the interpreted and compiled provider from the fresh editor processes, and retains the complete edited clients. The first run prepares Core in the checkout selected by `VIVE_BENCH_CHECKOUT`.

On the Xeon, the prepared default took 4.756 s for three edit transactions and 12 capture queries. The full schedule took 25.923 s for 18 transactions and 72 queries. Both original edited clients matched byte for byte. An empty Core cache added 63.875 s to prepare interpreted declarations and 85.179 s to build the compiled provider. [Complete setup, transaction and output measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/provider-edit-defaults.json.gz).

| Workload | Study IDs (each starts with `surface-`) | Measurement |
| --- | --- | --- |
| Frontend and imports | `frontend`, `module-edits`, [`module-graph`](module_graph/README.md), `inference` | Parser, checker and lowering time, fresh graph loads, changed revisions and public interfaces |
| Provider and public commands | `provider`, `provider-edits`, `exports`, `byte-batch` | Per-child wall time, CPU and Python-launched peak RSS, generated C and linked/object sizes |
| Representation | `layouts`, `slot-pressure`, `terminal-sharing`, `av1` | Admission, generated locals, cleanup blocks, Core/C/object bytes and original header-call time |
| Source and editing | `authoring`, `edits`, `byte-spelling`, `context-delivery` | Complete source, validated requests/replies, context selection and source reconstruction |
| Module authoring | `module-forwarders`, `resource-forwarders`, `module-outcomes`, `outcome-routing`, `outcome-products` | Matched complete source at different client counts, and a conditional bound for making shared policy declarations free |
| Operation authoring | `operation-context`, `operation-context-rows`, `operation-settlement`, `operation-positional-results`, `operation-named-results`, `operation-provider-scope`, `stored-choice` | Actual context encodings, outcome-row source and complete client/adapter inventories |
| Agent work | `agent-receipts` | Original attempts, failures, repairs, accepted tasks and provider usage, separated by cohort |

For a checkout comparison, run the same command twice with `VIVE_BENCH_CHECKOUT` pointing to each complete checkout. The JSON records the selected source revision. Keep each checkout's Core tools built at that revision. `--core-tools` can point artifact-only runs at a prepared executable directory. Public provider queries perform their usual Lake dependency refresh inside the selected checkout. `--lake`, `--clang`, `--cxx` and `--rustc` select toolchains.

The `surface-declaration-snapshot` study measures ordinary declaration queries and the snapshot and source readers on the original cursor and cleanup-policy providers. [Run the declaration study](declarations/README.md)

On macOS 26, the bundled Lean 4.19 linker can produce an unloadable declaration executable. Use the repository's Apple Clang link settings for the build and refresh (`LEAN_CC=/usr/bin/clang`, `MACOSX_DEPLOYMENT_TARGET=26.0`, and `LIBRARY_PATH` including the pinned Lean `lib/lean` and `lib` directories).

The original experiments distinguish an implemented source form from a spelling sketch, an in-process check from a cold build, and an observed provider request from a model target. The receivers preserve those boundaries. Historical agent attempts require no new model calls. Held-out agent work, broad incremental-compiler budgets and complete matched runtime profiles remain in [#76](https://github.com/vive-code-lang/vive/issues/76), [#77](https://github.com/vive-code-lang/vive/issues/77) and [#79](https://github.com/vive-code-lang/vive/issues/79).

The source authoring study also recounts every file in the original opaque-resource and reusable-collection inventories with both tokenizers. The tag-only outcome study compares the same DefraDB document-stream policy at the two original Surface revisions. It caches the pinned Core compiler modules on first use. Run `./benchmarks/bench study surface-nullary-artifacts` for the Core and C sizes, or add `--original` on Linux for the Clang and GCC optimized text comparison. [Field-level replay results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/surface/frontend-fields.json.gz)

The four settlement source accounts cover positional, named, canonical-row and provider-scoped clients. The terminal-drop study rebuilds two physical failure-policy clients with both original issuers and measures their emitted Core, C, machine text and ELF. [Commands and measured results](../../results/2026-11-02-history/surface-settlement-terminal.md)

`./benchmarks/bench study surface-crc32` uses the three existing CRC sizes with
the IEEE whole-message initial and final XOR. Its independent bitwise oracle
checks each implementation before timing. The portable bit-step arm matches
the authored Surface algorithm. The stdlib and native arms time complete
Surface bindings and direct Core entries with the same read-only data. Supply
a different Surface file or `--built DIR` to reuse prepared CRC controls.

`./benchmarks/bench study surface-ordering-decisions` replays the qualified
36-row host corpus, then times decisions over its already constructed inputs.
It accepts existing reviewed-tuple directories to skip rebuilding the observers.
The dynamic getter semantics have separate qualification in
[surface/tests/host-fields/captures](../../../surface/tests/host-fields/captures/README.md).

[Surface CLI startup and warm compiler clocks](../../results/2026-11-13-surface-cli-startup/README.md)
show the effect of the Python environment on fresh-command measurements.
The native frontend study compares the standalone, logical-package and framed entry points across compilers and CPUs. For the historical duplicated-versus-shared terminal experiment the study restores the original prototype from Git. Current layouts and slot-pressure results use the normal native frontend. [Frontend cutover study](../core/surface_frontend_cutover/README.md)

