# Isolate a standard library change

This study asks whether an edit to the library could speed up a workload
on [draft 519](https://github.com/vive-code-lang/vive/commit/48c3600fa1939bf5095aa952906e435182a9d691).
The compiler, runtime, workload and expected results stay fixed. The stock
side uses the wheel as installed. The study copies the package into a
temporary environment, patches its library for the other side, and undoes
that patch before applying the next one. Neither input tree is edited.

| Workloads | Edits tested separately |
| --- | --- |
| B-tree retention, keeping all, none or half of a set or map | Restore the earlier cursor that stores the node and position. Alternatively, require a complete two-word frame and load its position first. |
| Owned hash map, empty, singleton, growing and two reserved sizes | Skip probing an empty map in `contains` only, or in the shared lookup. |
| Stored UUIDv5 from a journal, portable and native SHA-1 | Inline the rolling schedule, run each phase in two groups of ten, or combine both edits. |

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
