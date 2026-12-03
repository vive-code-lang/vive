# Separate Core compilation on M5 Max

A shared library reads a four-byte field and publishes a generic decoded value with its consumed width. Two independently admitted clients use it. One caller proves the length guard before the call. The other accepts an arbitrary offset. Both link the same concrete generic worker. [Project sources](../../../core/tests/integration/packages/) · [Compiler study](../../studies/core/compiler_exports/packages.py)

## Build and edit latency

Seven runs per row on Apple M5 Max. Each cold run starts with an empty package cache and an installed compiler. Times are medians in milliseconds. Wall time includes startup, checking, Core optimization, Clang, linking and publishing the output. Driver time starts after argument parsing. RSS is the command's `wait4` high-water mark. Concurrent worker memory can overlap. [Memory measurement](../../native/rss_launcher.c)

| Change | Wall ms | Driver ms | Peak MiB | Procedures checked | Packages refreshed from IR | Objects compiled |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Empty package cache | 393.2 | 223.0 | 45.0 | 5 | 0 | 6 |
| No edit | 174.3 | 3.5 | 34.5 | 0 | 0 | 0 |
| Unused private helper | 200.3 | 29.8 | 44.4 | 1 | 0 | 0 |
| Reader byte order | 326.7 | 149.6 | 44.9 | 1 | 0 | 2 |
| Generic result width | 313.9 | 141.0 | 45.0 | 1 | 0 | 1 |
| Public parameter convention | 355.5 | 184.9 | 45.0 | 3 | 0 | 3 |
| Reader memory effects | 376.3 | 192.9 | 44.8 | 1 | 2 | 5 |
| Switch to ThinLTO | 300.1 | 124.6 | 56.2 | 0 | 0 | 6 |

The private edit stopped after checking its defining procedure. Changing the reader's byte order rebuilt its general worker and the caller that imported its body. Changing the generic's returned width rebuilt the one shared instance. Changing its callee's memory effects required fresh summaries in both clients. The unchanged frame inputs preserved their body admission. The public parameter change exercised the signature dependency in both clients.

## Native execution and size

Each row uses the same C host signature and the same byte sequence. A native process warms each library, then times four million calls. Three of every 256 offsets refuse. The harness verifies the returned words against its own little-endian decoder. Columns show the median of seven fresh processes per arm, in nanoseconds per call, and the linked Mach-O size in bytes. [Native timing harness](../../studies/core/compiler_exports/package_calls.c)

| Build | Direct ns | Guarded ns | Library bytes |
| --- | ---: | ---: | ---: |
| Whole-source nativeC | 1.78 | 1.53 | 16,864 |
| Separate objects | 3.94 | 2.51 | 17,160 |
| Separate objects with ThinLTO | 1.81 | 1.74 | 16,856 |

Ordinary separate linking leaves native call and argument-adaptation costs in this small workload. The guarded ThinLTO and whole-source medians differed by 0.21 ns here. A paired follow-up found identical instructions and a median of 1.33 ns for both. It also isolates the cost of each boundary and measures the DefraDB ranker. [Native call boundaries](call-boundaries.md)

The held-out DefraDB ranker compiled four source procedures into five native units. Its status and both outputs matched the whole-source native compiler on 108 combinations of index and condition buffers, including truncated input. A subsequent compiler change grouped its three private helpers. The follow-up measures both the resulting two-object library and the time to rebuild after editing a helper. [DefraDB ranker](https://github.com/vive-code-lang/vive/blob/4bbe67c9b3fc8ce5078574ce997d6e4218675ecc/ports/defradb/index_ranker/rank.vive) · [Private helper placement](private-helpers.md)

The compiler and study are pinned at `4bbe67c9b3fc8ce5078574ce997d6e4218675ecc`. The native compiler was `Apple clang version 21.0.0 (clang-2100.4.1.1)` on `macOS-26.7.2-arm64-arm-64bit`. Restore individual build samples, runtime samples and the ranker inputs and outputs with `python3 scripts/artifacts.py restore core-packages-m5 --from release`. [Evidence catalog](../../../docs/artifacts/catalog.json)
