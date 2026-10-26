# Library vector loops

This is a historical measurement of Core `6ce35bb5`. That compiler removed the
insertion/removal opcodes and C helpers, but replaced the Vive loops with a
separately implemented C bulk-move algorithm. It did not complete the intended
native-Vive migration. The recognizer has since been removed; the ratios below
must not be attributed to the corrected ordinary-source compiler.

This run compares it with an independently built Core `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7`,
Rust and C++ on Apple M5 Max/macOS arm64. C/C++ use Apple Clang 21 at `-O2`;
Rust 1.96 uses optimization level 2 and aborting panics. There is no LTO or CPU
pinning. The exact [environment](environment.json) and [768 raw rows](timings.tsv)
are retained. Each sample includes four complete lifecycles: construct the vector
and its two-owner records, perform up to 64 edits, compute the digest, and destroy
every remaining record. It does not measure DefraDB or prepared query inputs.

Ratios below are new Vive time divided by the named control. Brackets are the
inclusive first/third quartiles of 24 paired ratios, not confidence intervals.
Every prior-Vive interval crosses 1; this run does not establish a refactor speedup.
The observed costs match or slightly improve on this Rust control.

| Edits | Records | Positions | Prior Vive | Rust | C++ |
| --- | ---: | --- | --- | --- | --- |
| ordered_edits | 4096 | front | 0.999 [0.952, 1.021] | 0.990 [0.953, 1.018] | 0.679 [0.645, 0.708] |
| ordered_edits | 4096 | permuted | 0.967 [0.922, 1.025] | 0.968 [0.933, 0.996] | 0.630 [0.606, 0.641] |
| ordered_edits | 65536 | front | 1.002 [0.979, 1.014] | 0.968 [0.951, 0.993] | 0.632 [0.624, 0.639] |
| ordered_edits | 65536 | permuted | 0.987 [0.973, 1.026] | 0.985 [0.974, 0.998] | 0.643 [0.633, 0.648] |
| swap_edits | 4096 | front | 1.005 [0.957, 1.031] | 0.936 [0.899, 0.975] | 0.898 [0.869, 0.957] |
| swap_edits | 4096 | permuted | 0.959 [0.916, 1.025] | 0.934 [0.854, 0.973] | 0.883 [0.846, 0.906] |
| swap_edits | 65536 | front | 0.994 [0.959, 1.053] | 0.959 [0.931, 0.985] | 0.915 [0.873, 0.948] |
| swap_edits | 65536 | permuted | 1.001 [0.953, 1.018] | 0.957 [0.915, 0.974] | 0.905 [0.858, 0.929] |

Every arm passed the independent sequence/digest oracle for 0, 1, 2, 4, 16,
4,096 and 65,536 records before timing. One untimed warmup preceded the fixed
24 blocks; each of the 24 arm orderings occurs once per case. Allocation and
ownership traces are separate from timing: the [functional suites](../README.md)
check original pointers, release order, growth refusal and ordinary-loop
fallback. The benchmark itself does not count allocations.

Reproduce from `core/`, with an independently built previous source tree:

```sh
python3 -S bench/vector-shifts/compare.py --out /tmp/vive-vector-comparison \
  --previous-core /path/to/previous/core \
  --previous-revision 9e5bd7eff6890479ecba83b62c3e1c100e28e1a7 \
  --source-revision 6ce35bb5 --repeats 4
```

`compare.py` is the exact runner used here and is committed with this report;
`source_revision` identifies its compiler/library inputs. Original per-command
arguments, working directories, output and exits accompany the retained review
packet. Generated C and binaries remain outside Git.
