# Core runtime studies

Start with the owning-collection check to see how many allocations, frees and resizes occur as a set grows. To measure the time for the same kind of workload, use the [native suite](../../README.md). Keep the allocation observer and the clock in separate runs.

## Count set allocations

From the repository root on Linux with glibc, use Python 3.11+, the [pinned Lake toolchain](../../../core/README.md#try-it), Clang, clang++ and rustc. The x86-64 driver targets x86-64-v3. If you use a standalone Lean distribution, keep the host Clang first on `PATH` so it finds the system headers.

```sh
python3 core/bench/owned-collections/run.py --verify-only --out /tmp/vive-collection-check
awk 'NR == 1 || $1 == "set"' /tmp/vive-collection-check/allocations.tsv
```

The driver verifies the digest for the deque, map and set against a Python oracle at nine sizes. It also checks the seven smallest inputs with the Vive interpreter. On glibc, `allocations.tsv` records calls for 33 and 65,536 records. Compare `reserved=0` with `reserved=1` for the same implementation and record count. `allocations` counts newly acquired blocks, `reallocations` counts resizes of live blocks and `frees` counts releases. [Workloads and controls](../../../core/bench/owned-collections/README.md)

For latency at 4,096 keys, run the growing and reserved cases together.

```sh
./benchmarks/bench run hash-set-owned-grow-4096 hash-set-owned-reserved-4096 --out /tmp/vive-set-clocks
```

## Peak live bytes and payloads

The registered `runtime-set-heap` study counts live requested bytes and reads the two payload words at release. Its original 32- and 512-key checks completed in the [November 2 study](../../results/2026-11-02-curated/studies.tsv). The [earlier histogram](../../../core/bench/owned-collections/set-heap.tsv) uses 4,096 and 65,536 keys.

At `6110b25923` on a Xeon Platinum 8573C with Linux, glibc 2.39 and Clang 18, `./benchmarks/bench study runtime-set-heap -- --out /tmp/vive-set-heap` exited 1. The C++ and Rust rows completed. The first growing Vive set at 32 keys resized a live block, triggering `assert(!active || !old)` in the [interposer](../../../core/bench/owned-collections/set_heap.c). The output TSV therefore covers only the two controls. Use the allocation-count check above to observe resizes at this revision. A new peak-byte comparison requires an observer that accounts for those resizes.

For a deque or map, the separate [collection observer](collection_counters.py) already records live resizes and peak requested bytes. After building `nativeC`, use `python3 benchmarks/studies/runtime/run.py owned-collection-heap --out /tmp/vive-heap` and read `result.json`. Its inputs have 33 and 4,096 records.

## Find a historical observer

Use `./benchmarks/bench coverage QUERY --details` to find the original study and `python3 benchmarks/studies/runtime/run.py --help` for direct driver names. The [original guide](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/benchmarks/studies/runtime/README.md) describes the clock for each program, compiler, heap, instruction and handoff study. Follow the [frozen launcher](../../README.md#historical-performance-evidence) for the matching checkout and native case catalog. The [eight-lane resampler fixture](f32x8/README.md) retains its own source revision and license.

### Reuse the native batch programs

The historical `host` and `pipeline` studies each generate a 32-job index. The first run saves its binaries under `--out`. In the same compiler checkout, give that directory to `--batch-products` and choose a new `--out` to run the existing programs on a fresh input. The stage clock covers worker computation. The whole-process clock includes launch and file I/O. Both modes check every index byte. [Build and prepared-run receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/core/prepared-batch-products.json.gz)
