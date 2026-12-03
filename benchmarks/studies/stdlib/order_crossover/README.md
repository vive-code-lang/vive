# Slice sort crossover

The [November policy study](../../../results/2026-11-03-optimization-policy/README.md) tested where an adaptive sort should switch to insertion sort. It compared thresholds of 8, 16 and 32 elements. Each treatment also changes the initial repair allowance and the number of positions that earn the next exchange. The groups of five used by selection and the depth limit used by introsort have separate progress arguments.

## Reproduce the measured sort

Use the [measured library revision](https://github.com/vive-code-lang/vive/tree/24f0a2b27c528c097a24ce8fd556d4c719e04ecb/core) for the instrumented counts. The [driver](run.py) rewrites the Core sort source to insert comparison and swap counters. Its substitutions assume the syntax from that revision. In later Surface bodies, the instrumented source fails to parse. The [recorded sort table](../../../results/2026-11-03-optimization-policy/sort.tsv) gives both counts and timings for the original comparisons.

Build `nativeC` in the measured checkout using its pinned Lean toolchain. With Clang on the path, run the following command from the root of that checkout. The driver reads both the library and the sibling fixtures from that tree. Supply a new output directory. Use `--cpu N` on Linux to pin execution.

```sh
work=$(mktemp -d)
python3 benchmarks/studies/stdlib/order_crossover/run.py "$work/sort"
```

## Interpret a timing block

The word case uses integer order. A second sorts the same words by a four-round mixed key computed by each comparison. An owning record moves its rank, identity and separately allocated payload together. Six lengths straddle the cutoffs and reach 511 elements. The word cases exercise sorted, reverse, repeated, permuted and nearly sorted keys. The owning fixture supplies sorted, reverse, dispersed, all-tied and mountain-shaped keys.

Each timed region includes only the selected child sort. Input construction, draining and checking run outside it. Clocks interleave the three treatments in shuffled blocks. Separately instrumented exports count actual comparator calls and element swaps, including the exchanges in a reversal. Word digests must match an independent sort. On a final drain every owning identity must appear exactly once in descending key order. Equal-key permutations may differ between treatments. Use the existing owning sort and selection qualification for comparator refusals and destruction traces. The output retains every block, count and median in `results.json`.
