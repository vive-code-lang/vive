# Prototype and reference performance studies

Use these drivers to revisit the numeric frontend, layout models and reference interpreter. Each has its own input and unit. For example, the domain-width study computes a storage width from an interval. From the repository root with Python 3.11+, run the small check and inspect `report.json` in its output directory.

```sh
python3 benchmarks/studies/research/run.py domain-widths --check-only --artifacts /tmp/vive-domains
```

For the current Surface and Core compilers, start with the [study chooser](../README.md).

Use the direct command name in the middle column with `python3 benchmarks/studies/research/run.py STUDY`. The first column identifies the [historical catalog entry](../../README.md#historical-performance-evidence). Use `--help` for input size, sampling and toolchain options.

| Historical ID | Direct command name | Default work |
| --- | --- | --- |
| `prototype-native-arithmetic` | `native-arithmetic` | Checked arithmetic, native linker policy and public roots |
| `prototype-wasm-arithmetic` | `wasm-arithmetic` | Bare Wasm arithmetic profiles |
| `numeric-domain-artifacts` | `domain-artifacts` | Numeric-domain ABI guards and compiled footprints |
| `numeric-domain-widths` | `domain-widths` | Interval representation width |
| `layout-sharing-fold` | `layout-fold` | Descriptor sharing and selective layout specialization |
| `layout-index-proofs` | `layout-proof` | Index safety solver cost for layout descriptors |
| `prototype-query-cache` | `query-cache` | Synthetic clean, warm and edited query scheduling |
| `core-reference-calls` | `reference-calls` | Reference host entry reuse and nested call transfer |
| `core-reference-disposer` | `reference-dispose` | Reference resource disposer cost |
| `core-scalar-input-compile` | `scalar-input-compile` | Native compiler cost for immediate and repeated by-value arguments |
| `core-scalar-input-tokens` | `scalar-input-tokens` | Two BPE encodings over nine pairs of complete FFmpeg port procedures |
| `core-word-or-form` | `word-or-form` | Channelmap source tokens and compiled mask sizes |
| `core-fork-protocol-size` | `fork-protocol-size` | Selected worker join and full-table section sizes |
| `core-private-proc-compile` | `private-proc-compile` | Check and export 32/128-procedure call trees and the FFmpeg transcode driver |
| `core-backptr-export` | `backptr-export` | Fresh backpointer and adjacent-swap exports, a behavior-preserving cursor edit, six source forms, and adjacent/overlapping-window diagnostics. |
| `core-pcm-layout-exports` | `pcm-layout-exports` | 21 fresh PCM exports from the explicit and named producers, with C/object bytes, source tokens and the inline/shared bit-reversal study. |
| `bend-proof-erasure` | `bend-erasure` | Pinned Bend proof erasure and linked executable size |

## Recount source and prepare tools

The scalar-input source study counts each procedure from its declaration through the newline after `end`. In the public FFprobe example, passing constants directly to `probe_video_rate` reduced its count from 127 to 111 with `o200k_base` and from 131 to 115 with `cl100k_base`. Three original forms are available in public Git history. The module retains the other fifteen as text fixtures with their original revisions, paths and patch references. [Source manifest](scalar_inputs/forms.json)

For source-token counts and the index solver, pass `--python-env /path/to/venv` or set `VIVE_BENCH_RESEARCH_ENV` to an environment containing tiktoken or the pinned z3-solver. The runner loads the selected package directory with Python site startup disabled.

Use `--artifacts /tmp/vive-research` to retain generated sources, binaries, or individual SMT queries alongside `report.json`. `--check-only` uses 32 rows, two layouts and one timing sample for a smoke run. The checked arithmetic and layout-fold ELF comparisons use x86-64 Linux, the target of the historical no-std Rust trap instruction. The bare Wasm comparison runs wherever the installed Clang can target Wasm and Node can execute it. Rust Wasm requires its separately installed `wasm32-unknown-unknown` standard library.

The layout solver uses the pinned dependency in `requirements/research.txt`. Run the script using the interpreter with that dependency installed. For the compiled reference studies, build `nativeC` once in the Core directory and select it with `--core /path/to/core`. The short probes time the reference operation inside the linked executable and exclude source loading and process startup. Bend needs the source revision named in its original study. Pass that existing checkout with `--bend-checkout`.

The word OR study uses `tiktoken` with the original `o200k_base` and `cl100k_base` encodings. Its two small Vive files reproduce the full channelmap procedure from the linked revisions. For the worker protocol and Bend studies, `--check-only` on macOS executes a host correctness smoke. Their full section-size and linked ELF measurements run on x86-64 Linux.

The worker protocol study builds its two Lean planner modules on first use. To run it on a Linux machine without Lean, use `fork-protocol-size --emit-only --artifacts /tmp/fork-units` on the compiler host. Copy that directory to the worker and run `fork-protocol-size --fork-units /tmp/fork-units`. The worker compiles and executes the same generated C and reports the originating Core revision.

## Interpret the observations

For the reference and scalar compilation studies, `--before-core /path/to/before/core --core /path/to/after/core --samples 12` compares the same work in balanced process pairs. The report gives raw samples, median after/before ratios and order-statistic 95% intervals. The reference probe adapts the older loader outside the timed section and times entry preparation independently. Both compilers receive the same scalar procedures. A CLI usage invocation and a single-add export isolate startup and small-program costs.

The native arithmetic report includes the current prototype's release search and its three backend attempts. Its `build_seconds` includes frontend checking and emission for `vive-*` profiles. For the independent controls, it includes native compilation and linking. The file, text, padding and compressed byte counts measure different parts of the same linked library. The layout experiment models an anticipated generic backend and validates every descriptor using the original oracle. The domain-width model computes candidate storage widths, while the executable numeric frontend uses a 64-bit ABI.

The original Lean two-stack model, resource checker and scripted SSH fault trials establish correctness. Their retained reports contain no runtime performance samples. The separate reference disposer, SMT cost and third-party Bend artifact measurements above identify the performance experiments that actually ran.

The backpointer study requires both `nativeC` and `vive`. It reports whole fresh-process export time, C output size, and normalized overlap diagnostics. The archived edit has timings and commands but no edited source, so the replay recomputes the output cursor from the input cursor and back distance. Six of the eight original source-token rows retain their full source. The other two rows retain only their counts. The PCM study reads four public Git revisions for its producer sources and uses the runtime headers from each selected compiler. Both studies accept `--before-core` and `--core`.

The native arithmetic and layout-fold reports retain each ELF program header, including its file and memory extents. The Linux qualification independently reads all 294 headers in 37 freshly linked products. The original arithmetic and generic-sharing tables identify their own toolchains and layout counts. [Program-header observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/native-program-headers.json.gz)
