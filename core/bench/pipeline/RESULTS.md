# Batch frame indexer

These historical measurements use `pipelineC`, a specialized Lean model/DSL-to-C emitter, rather than the ordinary `nativeC FILE` compiler for `.vive` procedures. They do not establish that these algorithms were implemented in ordinary Vive. C rendering, host adapters and the native toolchain remain separate trust boundaries.

The four-worker Vive/C executable read a 13,263,491-byte batch, indexed it
and wrote the 2,861,540-byte index in a median **9.03 ms**. The same executable
design with a C++ kernel took 9.22 ms and with a Rust kernel took 8.88 ms.
All three stripped static executables were within 48 bytes of one another.
These comparisons use the same handwritten C file I/O, scratch allocation,
POSIX thread workers and result serialization.

The corpus contained 1,024 jobs. Of those, 576 indexed the entire packet,
256 reported a truncated frame, and 192 exhausted the supplied output buffer.
Every output file contained exactly the expected 712,312 frame offsets,
including valid prefixes from jobs that stopped early. It also recorded the
status, number of offsets written and stop position of every job.

## Process and worker-stage times

| Process | One worker stage, ms | One worker process, ms | Four workers stage, ms | Four workers process, ms |
|---|---:|---:|---:|---:|
| C host, emitted Vive kernel | 2.894 | 10.958 | 1.019 | 9.027 |
| C host, C++ kernel | 2.833 | 10.490 | 1.051 | 9.216 |
| C host, Rust kernel | 2.851 | 10.541 | 1.018 | 8.883 |
| C++ host and kernel | 2.757 | 10.312 | 1.168 | 9.324 |
| Rust host and kernel | 2.822 | 11.155 | 1.235 | 10.002 |

Each cell is the median of 15 fresh processes, one pass over the corpus per
process. Process timing begins at launch and ends after the output file is
written and the program exits. Stage timing starts after reading the input,
parsing the batch envelope and allocating scratch. It includes first-touch
of scratch, per-job calls, and worker creation and join. One worker calls the
kernel directly on the main thread. Four workers process static strided
partitions on three additional threads and the main thread.

Within the shared C host, the four-worker paired median **process** ratios
were 1.005× Vive/C++ and 1.020× Vive/Rust. The middle 11 of 15 paired
ratios were 0.940–1.067 and 0.988–1.075, respectively. Ratios use each
block's corresponding observations, so they can differ from dividing the two
displayed medians. [All blocks, execution orders and both timers](timings.tsv)

A second run rebuilt everything from a clean copy of the source and repeated
all 240 processes and all 9,136 direct ABI cases per kernel. Every output and
all five binary sizes reproduced. Four-worker, one-pass paired median process
ratios in the shared host were 0.967× against C++ and 0.983× against Rust.
In each run, the paired median time for Vive was within 4% of each
baseline. Their ordering changed between runs. [Repeat observations](repeat.tsv)

The runner also measured four passes over the same buffer set per process.
This gives a closer comparison of repeated kernel calls with less first-touch
and startup cost per call. The timing still includes the job lookup, the
function call, result stores and, for four workers, creation and join.

| Shared C host, kernel | One worker, four-pass stage, ms | Four workers, four-pass stage, ms |
|---|---:|---:|
| Vive | 7.219 | 2.436 |
| C++ | 7.256 | 2.459 |
| Rust | 7.462 | 2.477 |

Against C++ and Rust respectively, the four-pass Vive stage's paired
median ratios were 0.995× and 0.987× with one worker, and 0.995× and 0.982×
with four. The one-pass end-to-end times include work that cannot benefit
from a faster inner loop, including loading the corpus and serializing the
index. The page cache was warm. Writes followed ordinary local filesystem
semantics without a durability sync.

## Complete binary sizes

| Process | Index function, B | Linked .text, B | Stripped static executable, B |
|---|---:|---:|---:|
| C host, emitted Vive kernel | 110 | 630,093 | 846,968 |
| C host, C++ kernel | 109 | 630,093 | 846,968 |
| C host, Rust kernel | 137 | 630,157 | 847,016 |
| C++ host and kernel | 109 | 1,279,779 | 1,609,520 |
| Rust host and kernel | 137 | 1,006,441 | 1,307,976 |

All five executables contain their required runtime and system libraries.
We checked each ELF for an interpreter and dynamically required libraries.
The independent C++ host uses file streams, exceptions and `std::jthread`.
The Rust host uses `std::fs` and scoped threads. Both retain their standard
libraries as needed. The C host uses stdio and pthreads. These choices matter
more for file size than the observed differences in the inner loop. A program
whose I/O, threading and cleanup are themselves emitted from Vive would
require a further measurement. [Measured sizes](sizes.tsv)

## Checked behavior and reproduction

The [Lean indexer](../../Vive/Pipeline.lean) emits the batch's inner
operation. Each frame consists of one length byte and that many payload
bytes. The kernel writes the header offsets of complete frames. If the next
frame is truncated and capacity has run out, it reports truncation first.
The [direct ABI probe](boundary.py) verified all three native objects on
9,136 cases each. It checks the exact written prefix, untouched slots and
input, all 256 frame widths, zero-length null pointers, and failure precedence.
The process runner checked the entire index file, call count and entry count
after every one of 240 process executions.

The three shared-host builds link each kernel separately against
[one C driver](driver.c). In the independent [C++](host.cpp) and [Rust](host.rs)
hosts, result fields stay in input order and output scratch belongs to
disjoint jobs. Rust partitions mutable job references into strided lanes
before starting its timer. Timing and size differences between these hosts
include their memory layouts and libraries.

The native calls assume live, disjoint input, output and result storage.
Thread creation, storage assignment and OS file cleanup are host code.
Cancellation and thread failures during a job were outside this measurement.
The experiment exercises the success path for the outer batch envelope and
all three outcomes for its inner frames.

From the project root on Linux x86-64, with the pinned Lean toolchain, a
C/C++ static runtime and the Rust standard library installed, run

```sh
python3 bench/pipeline/run.py /tmp/vive-pipeline --cpus 42 44 46 40
```

The [runner](run.py) recreates the corpus, reference output, emitted source,
five stripped executables and both TSVs. The October 24, 2026 run used four
distinct cores on NUMA node zero of a shared Xeon Platinum 8573C. The
single-worker case used logical CPU 42 alone. Clang/Clang++ 18.1.3 and rustc
1.95.0 compiled separately at O3 for x86-64-v3. GNU ld 2.42 linked the
static, non-PIE binaries with unused-section collection and no build ID.
Ordering was randomized by block and balanced so each implementation occupied
each run position equally often within a worker/pass group.
