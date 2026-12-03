# Recursive resource disposal

Can a recursive release dispose of a deep chain on a 128 KiB pthread stack while preserving the release order? From the repository root, the [disposal driver](dispose.py) exports three Core programs, compiles their C hosts with Clang and launches them on that stack. Start with a short correctness run.

```sh
python3 benchmarks/studies/core/resources/dispose.py --core /path/to/after/core --before-core /path/to/before/core --check-only
```

The automatic and manually iterative slot-chain clients check the returned depth and every buffer acquisition and release. The mixed client traverses slot, buffer and compaction storage, keeps owner markers valid until release, and compares all twelve branching histories against the original stock release order. The default chain has 8,192 nodes. `--full` runs 262,144 nodes and records `-O2` and `-Os` object sections and compiler-reported static frame sizes. `--check-only` uses 32 nodes and still checks all twelve branching trees.

Pass `--before-core` and `--core` for the unification pair. Use `--original-core` at `61fe950a3`, `--fixed-core` at `d9cffebdd` and `--profile both` to include the original GCC and Clang controls. Build `nativeC` in each checkout first. The host reports the child exit status on a stack overflow. Static frame estimates, live child outcomes and observed heap releases are separate fields.

## Reference execution and release

The [historical catalog](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks) includes the `core-reference-memory-execution` study. It measures the reference machine and linked Lean disposer from the `1cf238635` to `2863bb293` trial. Its default denies the first allocation, then runs the same source through its successful return of 48. It counts the complete reference processes and a 256-field buffer release with Callgrind, then clocks the release without instrumentation. Every participating issuer must return the same complete result and disposer digest.

Use `--artifacts DIR` to keep each issuer's linked `ReleaseBench`. A later `--built DIR` reuses those programs and repeats the reference and disposer observations. `--all-cases` adds the second refused allocation and all five original disposer shapes with bounded repetitions. `--full --samples 24` uses the original shape repetitions and 120 pairs for two compilers. `core-reference-memory-exports` covers the five whole-compiler requests. `core-dev-loop-reference-memory-release` covers withdrawal, restoration and the Clang clients.

With the frozen Linux compiler, the prepared default took 6.53 and 6.67 seconds. Building the disposer added 0.64 seconds to a 7.18-second run. The complete five-shape runs took 30.81 seconds with bounded repetitions and 17.16 seconds with the original repetitions under different host load. The reference results and the per-release buffer witness matched across both schedules. [Recorded counts and outer times](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-reference-memory-default.json.gz)
