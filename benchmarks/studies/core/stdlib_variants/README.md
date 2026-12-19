# Isolate a standard library change

This study asks whether an edit to the library could speed up a workload
on [draft 519](https://github.com/vive-code-lang/vive/commit/48c3600fa1939bf5095aa952906e435182a9d691).
The compiler, runtime, workload and expected results stay fixed. The stock
side uses the wheel as installed. The study copies the package into a
temporary environment, patches its library for the other side, and undoes
that patch before applying the next one. Neither input tree is edited.

The [first study](https://github.com/vive-code-lang/vive/tree/b5e690254b14825332b6a4b1b3d97ce9ab021c5b/benchmarks/studies/core/stdlib_variants)
tested seven edits on this setup. See its
[Linux and macOS results](https://github.com/vive-code-lang/vive/actions/runs/50417530886).
This follow-up tests four edits on the same workloads.

| Workloads | Candidate |
| --- | --- |
| B-tree retention, keeping all, none or half of a set or map | Keep a two-word path frame and use the entry count to detect removals. The two variants differ only in which word they store first. |
| Owned hash map, empty, singleton, growing and two reserved sizes | Return false for an empty table and answer membership from the probe without projecting a value. |
| Stored UUIDv5 from a journal, portable and native SHA-1 | Process two rounds at a time. Hold the sixteen schedule words in eight pairs and reuse the same worker for each phase. |

Use the [placement study setup](../../../README.md#compare-function-placement)
with a clean draft 519 source tree and its matching wheel from
[run 50394411538](https://github.com/vive-code-lang/vive/actions/runs/50394411538).
From the checkout containing this study, use the same tree and interpreter
twice. Choose Clang, Clang++ and Rust as for the placement study.

```sh
python3 -m benchmarks.variants --before "$stock_tree" "$stock_python" \
  --after "$stock_tree" "$stock_python" --out "$results"
```

Add `--smoke` to exercise the same cases with shorter samples. Each
directory in `$results` has the applied `change.patch`, native
disassembly, `placement.json` and `comparison.tsv`. An after/before
ratio below one means the edit was faster. Check whether the native
instructions changed, then compare both link orders and seeds across
the eight matched offsets. The native SHA-1 case uses a different
implementation and serves as a control. These results apply to the
edited library on this wheel. Repeat the full suite and check the
affected proofs before adopting an edit.
