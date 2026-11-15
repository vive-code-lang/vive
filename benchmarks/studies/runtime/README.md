# Core runtime studies

This guide includes retained study recipes. Run `./benchmarks/bench study` for the current maintained selectors. For an older selector, search `./benchmarks/bench coverage QUERY --details` and use the direct driver or the [frozen benchmark checkout](../../README.md#historical-performance-evidence). Historical commands and results below describe their original study boundaries.

The native suite times an exported procedure through one ABI on all four implementations. These studies preserve the other boundaries in the development record. An ordinary executable reports its complete frame. A generated POSIX application performs actual file I/O and joins its workers. Allocation and instruction observers run separately from the clock.

Build the Core tools for the revision you want to measure, then select a study from the repository root.

```sh
(cd core && lake build nativeC pipelineC hostC Vive.Cleanup)
./benchmarks/bench coverage --area runtime --details
./benchmarks/bench study runtime-collections --core "$PWD/core" --out /tmp/vive-word-collections
./benchmarks/bench study runtime-set-heap --core "$PWD/core" --out /tmp/vive-set-heap
```

Run the same command with each revision's built `--core` and a separate output directory to compare releases. If a standalone Lean SDK comes first on `PATH`, select the host compilers with `--cc /usr/bin/clang --cxx /usr/bin/clang++`. The benchmark source and controls come from the suite checkout. Use a Git checkout for each compiler so the result records both revisions, tool versions and platform. An output directory retains generated products and the shared builder's command log for inspection. Run `./benchmarks/bench study` to list individual studies.

| Study | Measured boundary |
| --- | --- |
| `runtime-walk`, `runtime-collections` | Complete ordinary program invocation, including frame publication. Process startup is a separate column. |
| `runtime-pipeline`, `runtime-host` | A complete 32-job index. Report worker-stage time and time to launch, read, compute and write the verified index. |
| `runtime-host-events`, `runtime-foreign`, `runtime-foreign-buffers` | Actual signal delivery, FIFO behavior, worker ownership, releases and observed provider results. |
| `runtime-hash-storage-heap`, `runtime-hash-drain-heap`, `runtime-hash-resize-heap` | Word and owning map/set storage, clear/refill, drain and reserve/shrink calls. Each uses the native suite's Core source builder, C++ and Rust controls. |
| `runtime-hash-traversal-heap`, `runtime-sequence-traversal-heap`, `runtime-btree-consuming-heap`, `runtime-btree-clear-heap` | Physical allocation counts and peak live requested bytes for shared/consuming traversals and clearing. Tree clear also records live blocks and glibc usable bytes at the full, empty and final checkpoints. |
| `runtime-slice-iterator-counters`, `runtime-slice-chunk-counters` | Allocation counts in prepared resident slice queries and instruction, branch and simulated cache counts in the selected traversal workers. |
| `runtime-vector-traversal-instructions`, `runtime-vector-reverse-instructions`, `runtime-list-clear-instructions`, `runtime-heap-traversal-instructions`, `runtime-deque-drain-instructions`, `runtime-deque-filter-instructions` | Original scoped guest-instruction controls for traversal, clear, drain and retain. The marked deque scopes report collection work inside the measured region separately from the complete lifecycle. |
| `runtime-fifo-heap`, `runtime-deque-growth-heap`, `runtime-map-entry-heap` | Physical allocator calls and live storage during FIFO schedules, wrapped growth and cached/composed map entry lifecycles. Each uses the historical controls and checks all final owners were released. |
| `runtime-owned-collection-heap`, `runtime-owned-collection-profile` | Complete owned deque, map and set lifecycles. The heap observer counts live resizes and peak requested bytes. The Callgrind study reproduces the original 4,096-record entries and writes each detailed cache/branch report under `profiles/`. |
| `runtime-choice-allocation`, `runtime-set-heap`, `runtime-borrow`, `runtime-sparse-move`, `runtime-descriptor-choice` | Allocation attempts, live requested storage or release order as supported by each original observer. |
| `runtime-choice-scalar`, `runtime-handoff` | Tagged row store policy or complete delegated handoff with a same-provider C and empty-thread control. The latter records CPU placement and context switches. |
| `runtime-channels`, `runtime-resources`, `runtime-cleanup`, `runtime-handoff-size` | Real generated objects, paired representation controls, code-section sizes and, for the handoff, standalone static/system-linked images. |
| `runtime-boxed-instructions` | Callgrind instructions inside the selected box or restore operation. Each marked program returns the original reverse drain digest. |
| `runtime-scalar-inputs` | Core export and Clang compilation in separate processes. The [f32x8 sources](f32x8/README.md) preserve the three original resampler modules at `5d523711`. The runner supplies the storage capability spelling required by the selected compiler. |

Linux is required for GNU linker wrapping, the glibc allocation interposer, static ELF linking, `/proc` observations and CPU placement. Install Valgrind for instruction, cache and branch studies. The channel placement study needs two allowed physical cores. The default sample sizes check the operation and expose its costs. The linked historical cohorts retain the larger repeated, balanced measurements.

To reproduce the original first-call comparison, use the [retained ordered-tree study checkout](https://github.com/vive-code-lang/vive/tree/ffe98f2/benchmarks/studies/stdlib/ordered). From the root of that revision, run its checked map and set drivers with lazy and eager ELF binding.

```sh
python3 benchmarks/studies/stdlib/ordered/replay.py iteration --instructions --compiler "$PWD/core/.lake/build/bin/nativeC"
LD_BIND_NOW=1 python3 benchmarks/studies/stdlib/ordered/replay.py iteration --instructions --compiler "$PWD/core/.lake/build/bin/nativeC"
```

The dynamic linker can resolve `memcpy` during the first cursor clone. With eager binding it resolves that symbol before the worker starts. Compare the 9-key and 127-key controls across both compiler revisions.


### Reuse the native batch programs

Keep the first host or pipeline build with `--out`. Give the matching issuer and saved directory to `--batch-products` for subsequent runs. Both modes create a new 32-job input, check every index byte, record stage and whole-process time, and measure the real executable and named kernel sizes.

```sh
./benchmarks/bench study runtime-host -- --core "$core" --out "$work/host"
./benchmarks/bench study runtime-host -- --core "$core" --batch-products "$work/host" \
  --out "$work/host-observed"
```

The five-program pipeline ran in 0.352–0.353 s with its saved products. The host adds the checked generated POSIX host and ran in 0.371–0.393 s. All 15 and 18 process observations retained their original job counts, index lengths, executable sections and named symbol extents. The matching source-build commands took 14.156 s and 22.094 s. [Source and prepared batch measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/core/prepared-batch-products.json.gz).
