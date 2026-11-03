# Slice sort crossover

Compare 8-, 16- and 32-element insertion leaves under the shipped adaptive sort. Each treatment also changes the initial repair allowance and the number of positions that earn the next exchange. The groups of five used by selection and the depth limit used by introsort have separate progress arguments.

From the repository root, run `python3 benchmarks/studies/stdlib/order_crossover/run.py /tmp/vive-order-study`. Pass `--cpu N` on Linux to pin execution. The directory must be new. The study uses the built Core native C exporter and Clang. It runs independently from the default benchmark suite.

The word case uses integer order. A second sorts the same words by a four-round mixed key computed by each comparison. An owning record moves its rank, identity and separately allocated payload together. Six lengths straddle the cutoffs and reach 511 elements. The word cases exercise sorted, reverse, repeated, permuted and nearly sorted keys. The owning fixture supplies sorted, reverse, dispersed, all-tied and mountain-shaped keys.

Each timed region includes only the selected child sort. Input construction, draining and checking run outside it. Clocks interleave the three treatments in shuffled blocks. Separately instrumented exports count actual comparator calls and element swaps, including the exchanges in a reversal. Word digests must match an independent sort. On a final drain every owning identity must appear exactly once in descending key order. Equal-key permutations may differ between treatments. Use the existing owning sort and selection qualification for comparator refusals and destruction traces. The output retains every block, count and median in `results.json`.
