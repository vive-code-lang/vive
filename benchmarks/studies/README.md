# Choose a benchmark study

Use a study when the cost you care about spans several operations, such as compiling a package, serving a request or applying an edit. To time one native operation on fixed inputs across compiler revisions, use the [native suite](../README.md).

From the repository root, list the studies in this checkout. Pass driver options after `--`. For example, to see how to select the journal filesystem for the key-value service, run the second command.

```sh
./benchmarks/bench study
./benchmarks/bench study durable-kv -- --help
```

## Choose what to observe

| Question | Guide |
| --- | --- |
| How long does each compiler take to rebuild the same library after an edit? | [Paired package builds](core/compiler_exports/README.md#compare-package-builds) |
| What does it cost to compile and bind a large set of host addresses? | [Host binding costs](core/compiler_exports/README.md#host-binding-costs) |
| How much of a compiler export is spent planning ranges? How much does a checked shift cost to compile and call? | [Range planning](core/range_planning/README.md), [checked word shifts](core/word_guards/README.md) |
| How much work does a provider-backed source edit perform? How fast are checksum and ordering calls through Surface? | [Surface studies](surface/README.md) |
| Does reserving a collection change its memory use? | [Allocation observers and their supported traces](runtime/README.md) |
| How do the pre- and post-unification compilers copy disjoint slices? | [Slice copies with frozen compilers](stdlib/scalar_slice_copy/README.md) |
| Does the change affect the output or runtime of an actual codec or filter graph? | [FFmpeg](ffmpeg/README.md) |
| Does the change pay off during query execution, index creation, journal writes or HTTP replication? | [DefraDB](defradb/README.md) |
| What does a durable TCP write cost, including the journal sync? | [Key-value service](durable_kv/README.md) |
| Can two authors implement and review a conditional write faster at the same token budget? | [KV authoring](kv_authoring/README.md) |
| How do complete single-threaded programs compare with C++ and Rust? | [Benchmarks Game](../../examples/benchmarks-game/README.md) |

For a study that compiles a current application source under `ports/ffmpeg/` or `ports/defradb/`, fetch it from the pinned project revision with `./benchmarks/bench inputs ffmpeg` or `./benchmarks/bench inputs defradb`. Historical studies identify their own source revisions in their guides.

The [suite manifest](../suite.toml) records each registered study's ID and command. Some studies also have a direct driver. For example, the [Surface lift](core/surface_lift/README.md) compares matched Surface and Core programs, [module checking](surface/module_graph/README.md) compares a fresh CLI process with a persistent compiler after edits, and the [native export-group study](surface/native_groups_lto/README.md) uses a pinned compiler to measure link-time optimization on a C consumer. Follow the guide's working directory and toolchain instructions for these drivers.

## Read or repeat an earlier result

A retired `./benchmarks/bench study` selector in a dated guide belongs to the earlier catalog at `ffe98f2425`. To look it up from the current checkout, search by title, source or selector. This example finds the original FFmpeg rational-arithmetic comparison.

```sh
./benchmarks/bench coverage avutil-rational-public --details
```

Read the source revision, metrics and receiver in the result. For the old launcher command, use the [frozen catalog and recipes](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks) at that revision. See the [historical index](../README.md#historical-performance-evidence) for the original reports. Reading saved observations recomputes statistics for the original host and binary. A fresh measurement needs the inputs, compiler, runtime and timing boundary named by the study. Use the [artifact guide](../../docs/artifacts/README.md) to restore raw evidence.

Several archived experiments have readers in this checkout. Use [FFmpeg utilities](avutil/README.md) for saved utility-call timings, [Flat search](defradb_flat/README.md) for stored neighbor rankings, [source accounting](authoring_history/README.md) for tokenizer counts and [prototype studies](research/README.md) for numeric and layout controls.

For a new study, explain the decision, name the independent check and give one command that produces a readable result. Say which preparation and validation steps fall outside the clock. Link the dated report from the guide and add the study to the manifest if it belongs in the maintained selection. See the [benchmark policy](../POLICY.md) and [documentation standards](../../docs/documentation.md).
