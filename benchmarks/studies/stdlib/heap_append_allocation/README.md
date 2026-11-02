# Heap append allocation and syscall observations

Four checked implementations at `d940b2b` construct two binary heaps, append one into the other, pop up to 16 ordered items and release the remaining storage. The ordinary implementation grows to the exact required capacity. The three experiments grow geometrically, adopt the larger donor's heap order into a pre-reserved smaller receiver, or combine those two changes. The word and owning-record clients check a digest of the ordered removals. The source, clock, release compiler and target flags are shared by all four arms.

The two original observers have different boundaries.

| Observer | Original unit | Complete schedule |
| --- | --- | --- |
| Reallocation | glibc calls inside a batch of complete heap lifecycles | Four policies × two payloads × two sizes × four splits × one and calibrated repeats. The 128 processes yield 96 nonempty realloc rows. |
| Syscalls | All `brk`, `mmap`, `mremap` and `munmap` calls from program launch through exit | Six default-policy and eight fixed-threshold word processes. Each runs 64 lifecycles at 65,536 elements. |

The realloc interposer calls glibc directly, records each request size, whether the previous pointer existed and whether the returned pointer moved, then reports six allocation and release counters. It also records the 32 processes that made no realloc request. The syscall runs use the ordinary executable without the interposer. Fixed runs set the mmap threshold to 2 MiB and top padding to 128 KiB. Their low and high trim thresholds are 128 KiB and 8 MiB. The elapsed field printed by the original clock is retained in the raw process output. This receiver reports allocation and syscall observations.

## Replay

The defaults run eight one-repeat allocation audits and six 64-repeat syscall panels. Each selected program must return the independently computed digest. Linux x86-64, Clang 18 and glibc are required. The syscall selector also uses `strace`.

```sh
./benchmarks/bench study stdlib-heap-append-realloc-observations
./benchmarks/bench study stdlib-heap-append-allocator-syscalls
./benchmarks/bench study stdlib-heap-append-realloc-observations -- --all --output /tmp/heap-realloc.json
./benchmarks/bench study stdlib-heap-append-allocator-syscalls -- --all --traces /tmp/heap-strace
```

The normal `retained` role relinks the eight original checked C units with the original driver, runtime headers and compiler flags. `--compiler historical` rebuilds the release compiler from public commit `d940b2b` and requires its eight reissued units to equal the retained ones. `--compiler before` and `--compiler after` use the same original workloads and placement policies with the two frozen compiler editions. These source-built roles require Lean. Use `--core PATH` to reuse a matching build, `--check-only` for the uninstrumented caller, and `--all --archived-only` to reconcile the original raw process traces against the saved tables. `--case append_words-65536-m1` selects the small-donor allocation batches. `--case fixed-geo-low-1` selects one fixed-threshold syscall panel.

The archived clock comparison used all 24 arm orders. Its separate allocation and syscall processes are the subjects here. The queue native timing cases and the earlier Rust and C++ heap append controls retain their own timing boundaries. [Original paired clock and relocation tables](../../../cases/stdlib/queues/std_queue_common/paired_receipts.py)

## Linux observations

With a small donor, the 65,536-word exact-growth arm requested 524,288 bytes and the geometric arm requested 1,032,192. Each moved the prior backing on all 1,239 calibrated repetitions. With the receiver and donor reversed, both moved once and grew in place on the remaining 1,443 repetitions. The two default-allocator small-donor processes made 192 and five `brk` calls during 64 lifecycles. With fixed mmap and top-pad settings, each made 195 `brk` calls at low trim and five at high trim. These are measurements of glibc 2.39 and the original executable geometry. [Original default counts](inputs/default-calls.tsv) · [Original fixed counts](inputs/fixed-calls.tsv)

The release compiler regenerated all eight retained C units, and all eight corresponding Clang objects were byte-identical. Relinking the retained C, reissuing the original source and compiling with each frozen issuer reproduced all 128 allocation counter sets and 14 syscall panels, with 568 independently checked process digests. The public defaults took 0.27 seconds for realloc and 0.25 seconds for syscalls with warm products. Cold relinks took 1.68 and 0.52 seconds. [Linux qualification](qualification-linux.json)
