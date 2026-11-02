# Core runtime studies

The native suite times an exported procedure through one ABI on all four implementations. These studies preserve the other boundaries in the development record. An ordinary executable reports its complete frame. A generated POSIX application performs actual file I/O and joins its workers. Allocation and instruction observers run separately from the clock.

Build the Core tools for the revision you want to measure, then select a study from the repository root.

```sh
(cd core && lake build nativeC pipelineC hostC Vive.Cleanup)
./benchmarks/bench coverage --area runtime --details
./benchmarks/bench study runtime-collections --core "$PWD/core" --out /tmp/vive-word-collections
./benchmarks/bench study runtime-set-heap --core "$PWD/core" --out /tmp/vive-set-heap
```

Run the same command with each revision's built `--core` and a separate output directory to compare releases. If a standalone Lean SDK comes first on `PATH`, select the host compilers with `--cc /usr/bin/clang --cxx /usr/bin/clang++`. The benchmark source and controls come from this suite. Each result records both Git revisions, tool versions and platform. An output directory retains generated products and the shared builder's command log for inspection. Run `./benchmarks/bench study` to list individual studies.

| Study | Measured boundary |
| --- | --- |
| `runtime-walk`, `runtime-collections` | Complete ordinary program invocation, including frame publication. Process startup is a separate column. |
| `runtime-pipeline`, `runtime-host` | A complete 32-job index. Report worker-stage time and time to launch, read, compute and write the verified index. |
| `runtime-host-events`, `runtime-foreign`, `runtime-foreign-buffers` | Actual signal delivery, FIFO behavior, worker ownership, releases and observed provider results. |
| `runtime-choice-allocation`, `runtime-set-heap`, `runtime-borrow`, `runtime-sparse-move`, `runtime-descriptor-choice` | Allocation attempts, live requested storage or release order as supported by each original observer. |
| `runtime-choice-scalar`, `runtime-handoff` | Tagged row store policy or complete delegated handoff with a same-provider C and empty-thread control. The latter records CPU placement and context switches. |
| `runtime-channels`, `runtime-resources`, `runtime-cleanup`, `runtime-handoff-size` | Real generated objects, paired representation controls, code-section sizes and, for the handoff, standalone static/system-linked images. |
| `runtime-boxed-instructions` | Callgrind instructions inside the selected box or restore operation. Each marked program returns the original reverse drain digest. |
| `runtime-scalar-inputs` | Core export and Clang compilation in separate processes. The [f32x8 sources](f32x8/README.md) preserve the three original resampler modules at `5d523711`. The runner supplies the storage capability spelling required by the selected compiler. |

Linux is required for GNU linker wrapping, the glibc allocation interposer, static ELF linking, `/proc` observations and CPU placement. Install Valgrind for the boxed-slice instruction study. The channel placement study needs two allowed physical cores. The default sample sizes check the operation and expose its costs. The linked historical cohorts retain the larger repeated, balanced measurements.
