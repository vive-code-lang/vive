# Core runtime studies

To see whether reserving capacity reduces an owning set’s memory use, run `runtime-set-heap`. It observes the allocator during insertion, duplicate insertion, lookup, removal and destruction. For elapsed time, use the [native suite](../../README.md) with the allocator observer disabled.

## Peak live bytes and payloads

Run from the repository root on an x86-64-v3 Linux host with glibc, Python 3.11+, the [pinned Lean toolchain](../../../core/README.md#try-it), Clang, clang++ and rustc. If you use a standalone Lean distribution, keep the host Clang first on `PATH` so it finds the system headers.

```sh
(cd core && lake build nativeC)
./benchmarks/bench study runtime-set-heap -- --out /tmp/vive-set-heap
awk 'NR == 1 || $3 == "vive"' /tmp/vive-set-heap/set-heap.tsv
```

A successful run writes 12 rows to `set-heap.tsv` and `result.json`. The last command shows the four Vive rows. Compare `reserved=0` (grow as keys arrive) with `reserved=1` (reserve space for all keys at creation) at the same `records` count. C++ and Rust run the same 32- and 512-key traces. The JSON also records the suite and compiler revisions, host and toolchains.

| Field | How to read it |
| --- | --- |
| `allocations`, `frees` | Newly acquired blocks and released blocks during one invocation. The counts must balance when the set and all query keys have been dropped. |
| `reallocations` | Successful resizes of a live block, including resizes that keep the same address. A failed request to grow a block leaves its original size in the ledger. |
| `peak_requested_bytes` | Largest sum of live requested sizes. At a successful resize, the new size replaces the old one. This measures storage held by the program at allocator call boundaries. |
| `total_requested_bytes` | Sum of the full size of each successful allocation and resize. For a block acquired at 64 bytes and grown to 96 bytes, the cumulative total is 160 bytes and the peak for that block is 96 bytes. |
| `physical_payloads`, `words_0_0` through `words_1_3` | Count and histogram of the two-word payloads read at release. The checker compares all eight bins with the expected key sequence and verifies the workload digest. |

At 32 keys there are 32 initial payloads, 16 duplicates, 33 lookup keys including the miss and 16 removal keys. All implementations must therefore release 97 payloads regardless of reservation. The 512-key trace produces 1,537. See the [workload and earlier 4,096- and 65,536-key measurements](../../../core/bench/owned-collections/README.md#set-allocation-and-lookup-cost), the [glibc observer](../../../core/bench/owned-collections/set_heap.c) and the [histogram check](../../../core/bench/owned-collections/set_heap.py).

## Count set allocations

For an independent check of the collection digest across nine sizes, run the owning-collection driver. It also exercises the deque and map. The seven smallest inputs are checked with the Vive interpreter. On glibc, `allocations.tsv` breaks down calls by allocator function for 33 and 65,536 records.

```sh
python3 core/bench/owned-collections/run.py --verify-only --out /tmp/vive-collection-check
awk 'NR == 1 || $1 == "set"' /tmp/vive-collection-check/allocations.tsv
```

For the deque and map at 33 and 4,096 records, run `python3 benchmarks/studies/runtime/run.py owned-collection-heap --out /tmp/vive-heap` after building `nativeC`. Read `result.json` for live resizes and peak requested bytes. [Collection observer](collection_counters.py)

For set latency at 4,096 keys, run the growing and reserved cases together.

```sh
./benchmarks/bench run hash-set-owned-grow-4096 hash-set-owned-reserved-4096 --out /tmp/vive-set-clocks
```

## Find a historical observer

Use `./benchmarks/bench coverage runtime-set-heap --details` to find the original set study and `python3 benchmarks/studies/runtime/run.py --help` for direct driver names. The [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/runtime/README.md) describes the clock for each program, compiler, heap, instruction and handoff study. Follow the [frozen launcher](../../README.md#historical-performance-evidence) for the matching checkout and native case catalog. The [eight-lane resampler fixture](f32x8/README.md) retains its own source revision and license.

### Inspect the code behind a counter

Run `python3 benchmarks/studies/runtime/run.py boxed-instructions --out /tmp/boxed-counts` on Linux with Valgrind, a C compiler and Rust. Each payload directory keeps the C unit and `interface.json` from one Core export. The study gives the two conversion workers external, non-inlined definitions in `marked.c` so Callgrind can count each call. The counts apply to the marked build.

`deque-drain-instructions` and `deque-filter-instructions` mark their measured workers the same way. `slice-iterator-counters` and `slice-chunk-counters` bind the original traversal worker to a prebuilt fixture using the same manifest. In all five studies, `commands.json` records the export and build commands.

### Reuse the native batch programs

The historical `host` and `pipeline` studies each generate a 32-job index. The first run saves its binaries under `--out`. In the same compiler checkout, give that directory to `--batch-products` and choose a new `--out` to run the existing programs on a fresh input. The stage clock covers worker computation. The whole-process clock includes launch and file I/O. Both modes check every index byte. [Build and prepared-run receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/core/prepared-batch-products.json.gz)
