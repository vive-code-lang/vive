# Measure an isolated library edit

Use this study when you want to know whether one library edit improves a
workload. Both arms use the same source tree, compiler wheel, runtime
and workloads. The runner measures the installed library against a
temporary copy with one patch applied. It removes the patch before testing
the next edit. Your source tree and installed package stay unchanged.

| Stock revision and wheel | Patch | Question |
| --- | --- | --- |
| [521](https://github.com/vive-code-lang/vive/commit/20134e092b5cbfcc20bdda48b3133e3ea3b90ce2) · [wheel](https://github.com/vive-code-lang/vive/actions/runs/50447944622) | [B-tree traversal](btree-edge.patch) | Can a path that records its incoming edge reduce work when retaining all, none or half of a set or map? |
| 521 | [Byte lookup](lookup-grid.patch) | Can the ARM64 worker reuse a single table across short rows? Compare packed, padded and wide inputs. The two-byte lookup serves as a control. |
| [519](https://github.com/vive-code-lang/vive/commit/48c3600fa1939bf5095aa952906e435182a9d691) · [wheel](https://github.com/vive-code-lang/vive/actions/runs/50394411538) | [Low word first](btree-low-first.patch) and [high word first](btree-high-first.patch) | Does the order of the two words used to track a path affect set or map retention? |
| 519 | [Map membership](map-direct.patch) | Can membership use the probe result directly? Compare the empty table with singleton, growing and reserved tables. |
| 519 | [SHA-1 schedule](sha1-pairs.patch) | Does processing two rounds at a time speed up a stored UUIDv5? The native SHA-1 worker serves as a control. |

Run [Compare Vive](../../../../.github/workflows/compare.yml) with
`study=variants`. Use one wheel run from the table for both inputs, its
full commit for `candidate_revision` and leave `draft_sources` off.
The stock revision selects the patches.

For a local run, prepare the [comparison tools](../../../README.md#compare-function-placement),
a checkout of the stock revision and a Python environment with its wheel.
Run the following from the checkout containing this study.

```sh
python3 -m benchmarks.variants --before "$stock_tree" "$stock_python" \
  --after "$stock_tree" "$stock_python" --out "$results"
```

Add `--smoke` for shorter samples. Each patch has its own directory
containing `change.patch`, native disassembly, `placement.json` and
`comparison.tsv`. A ratio below one means the edit ran faster.
Compare both link orders and seeds at matched offsets. Check whether
the instructions changed. Repeat the full suite and check the affected
proofs before using an edit in the library.
