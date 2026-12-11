# Forwarding loads across independently owned buffers

`mirror.vive` is a synthetic prefix loop. It updates an input word, writes to
a separate scratch owner, and reads the input word again. Core can reuse a
word from a previous load and a word from a previous store across those
scratch writes. The returned digest observes the updated input words. The
scratch buffer is dropped at the end of the call. With bounds optimization
and stable owner descriptors already enabled, Clang 18 emitted three indexed
reads per iteration. Two were folded
into memory operands of an add and an XOR. Forwarding left one indexed read.
The two Vive compiler outputs differed at exactly those assignments.

A move invalidates observations that depend on either its source or its
destination. The [`move_reads` fixture](../../../tests/integration/checked_optimizer/accesses.vive)
reuses a word after moving a different owner, then swaps the owners. The
last load must check the replacement owner and can refuse.

The table gives median time per public buffer export on a Xeon Platinum 8573C,
in microseconds. Each call copies the input, allocates the scratch buffer,
computes the digest and releases both owners. Four compiler snapshots ran in
all 24 orders on logical CPU 67 with Clang 18.1.3 `-O3 -march=x86-64-v3`
and the same runtime. Each order used a common seed per input size.

| Words | Baseline | First optimizer batch | With descriptors | With forwarding |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 14.31 | 13.79 | 13.32 | 6.50 |
| 131,072 | 1,032.97 | 1,017.31 | 1,001.78 | 782.01 |

The baseline compiler was `7eaff4039244eaad4af2e3fb33541e0ab83dee79`.
The first optimizer batch already eliminated redundant bounds checks.
The final compiler was the second optimizer batch before subsequent flow
changes. The last two columns isolate forwarding on this workload. The medians of
their paired time ratios were 0.488 and 0.777. Each timed digest was checked
against an independent wrapping-word recurrence. [Raw samples](timings.tsv)

Run `python3 bench/optimizer/forward-loads/check.py` from `core/` to compare
native failure paths with Core execution and the exported loop with its
independent oracle. The measurement script accepts nativeC executables or
saved generated C, and emits the assembly alongside the timings.

```sh
python3 bench/optimizer/forward-loads/measure.py --cpu 67 --out /tmp/vive-forward \
  --kernel before /path/to/pre-forward/nativeC --kernel after .lake/build/bin/nativeC
```
