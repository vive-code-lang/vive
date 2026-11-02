# Heap backing placement and glibc trim clocks

Both studies time a complete heap lifecycle. The program fills two heaps, appends them, pops up to sixteen items, checks the returned digest and releases the remaining contents. The clock and independent digest come from d940b2b. The [shared heap builder](../heap_append_allocation/prepare.py) relinks the eight original issued C units or checks a new historical export byte-for-byte.

| Selector | Ordinary shapes | Original shapes | Full intervals | Calibration children |
| --- | --- | --- | ---: | ---: |
| `queues-allocator-trim-threshold-during-asymmetric-heap-append` | 65,536 words, small donor | Small donor and small receiver | 192 | 16 |
| `queues-heap-append-backing-placement-and-geometric-reserve` | 65,536 entries, small word donor and pre-reserved small owner receiver | Words and owners, 4,096 and 65,536 entries, four heap splits | 1,536 | 128 |

The backing study compares the original checked implementation, geometric growth, adoption of the larger donor's heap order into the existing backing, and both policies together. The trim study runs two physical word-heap binaries, original and geometric, under each threshold. glibc receives a 2 MiB mmap threshold and 128 KiB top padding in every trim child. The trim threshold is 128 KiB or 8 MiB. The backing clock uses the host's ordinary allocator defaults.

```sh
./benchmarks/bench study queues-allocator-trim-threshold-during-asymmetric-heap-append -- --cpu 2 --artifacts /tmp/heap-trim
./benchmarks/bench study queues-heap-append-backing-placement-and-geometric-reserve -- --profile original --compiler historical --cpu 2 --artifacts /tmp/heap-backing
./benchmarks/bench study queues-heap-append-backing-placement-and-geometric-reserve -- --history-only --artifacts /tmp/heap-backing-original
```

Use an available Linux CPU and a new artifact directory. The default uses Clang 18, the original issued C and the source operator’s fixed-count mode. Each backing interval runs one complete lifecycle, and each trim interval runs four so the allocator is reused inside the child. Every cell runs all 24 orders of its four arms. `--profile all` measures every original shape with the two-stage 10 ms calibration. `--profile original` restores the source's 180 ms target. `--compiler before` and `--compiler after` issue the same four source policies with the frozen Core compilers. `--sources-only` stages the original source operator and its eight checked clients.

Every child reports its accumulated result and elapsed nanoseconds. The receiver checks those fields, exit status, arguments, affinity, allocator settings, common repetition count and all 24 arm orders. `--history-only` regrades the original 1,872 physical children and all 162 displayed paired quartiles using the retained dispatch and timing tables. The original clock keeps every completed group in its balanced rotation. The clock reports per-arm lifecycle medians separately from paired quartiles and actor preparation.

The original launch scripts and process logs are in [inputs](inputs/). The 96 physical realloc records are measured by `stdlib-heap-append-realloc-observations`. The 14 original whole-process memory syscall panels are measured by `stdlib-heap-append-allocator-syscalls`. Their counters have separate processes and denominators. The native queue cases provide the contemporary Clang++ and Rust controls for their registered geometries.

The Linux reissue checked all 1,872 physical children in each of the historical, pre-unification and post-unification source grids. With 65,536 words and a small donor, the historical geometric-reserve arm took 0.379× the exact-reserve arm's time under the default allocator. In the separate trim experiment with fixed mmap and top-pad settings, raising the trim threshold from 128 KiB to 8 MiB took 0.363× the low-threshold time for exact reserve. Both comparisons use paired child times. The original source tables, fresh role medians, quartiles and warm outer times are available in the [Linux qualification](qualification-linux.json).
