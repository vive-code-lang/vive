# Generated batch host

These historical measurements use `hostC`, a specialized Lean model/DSL-to-C emitter, rather than the ordinary `nativeC FILE` compiler for `.vive` procedures. They do not establish that these algorithms were implemented in ordinary Vive. C rendering, host adapters and the native toolchain remain separate trust boundaries.

Vive emitted the batch application's `main`, worker loop, joins, I/O retry
loops, cleanup branches and frame-indexing kernel. With four workers it
read a 13,263,491-byte batch and wrote the 2,861,540-byte index in a median
**9.10 ms**. The handwritten C host using the same emitted kernel took
9.76 ms. The independently written C++ and Rust applications took 9.55 ms
and 9.77 ms. All 384 process runs wrote the exact index and reported the
expected call and entry counts. [Raw timings](timings.tsv)

## Matched workload

The runner imports the [existing batch corpus and oracle](../pipeline/run.py).
There were 1,024 jobs and 712,312 stored offsets, including prefixes of
early exits. Of the jobs, 576 finished, 256 were malformed and 192 ran out
of output capacity. We compared the new input and expected output against
the October 24 run byte for byte. Each process reads the complete file,
allocates scratch, indexes the packets and writes the actual offset file.
All implementations use static strided partitions with the parent as one
worker.

| Application | One worker stage, ms | One worker process, ms | Four workers stage, ms | Four workers process, ms |
|---|---:|---:|---:|---:|
| Generated host and index | 2.839 | 11.507 | 1.053 | 9.097 |
| C host and emitted index | 2.853 | 11.665 | 1.020 | 9.756 |
| C++ host and index | 2.836 | 10.984 | 1.155 | 9.552 |
| Rust host and index | 2.841 | 12.210 | 1.242 | 9.770 |

These are one-pass medians. The generated host processed **250.9 million
offsets/s** during the one-worker stage and **61.9 million/s** for the entire
process. With four workers it processed **676.2 million/s** and **78.3
million/s**, respectively. The stage includes indexing, startup and joins of
any child workers and first-touch of scratch. Process time also includes
launch, file I/O, allocation, packing the output and exit.

| Four-worker generated/reference | Median process ratio | Central 20 of 24 |
|---|---:|---:|
| Handwritten C host with same kernel | 0.951 | 0.868–1.073 |
| C++ application | 0.949 | 0.913–1.039 |
| Rust application | 0.938 | 0.863–1.037 |

Each ratio compares the two runs in the same block. The four-worker
generated/C-host **stage** ratio was 0.999. Most of the observed full-process
difference is outside the worker stage. The generated application uses raw
descriptor I/O, the C host uses stdio, and the C++ and Rust hosts use their
standard libraries. The generated host also polls for cooperative
cancellation. With one worker the median whole-process ratios were 1.011,
1.061 and 0.938 against those same three references. These measurements
cover one shared x86-64 host, buffered files, and a warm page cache.

| Four passes over the same jobs | One worker stage, ms | Four workers stage, ms |
|---|---:|---:|
| Generated host and index | 7.338 | 2.389 |
| C host and emitted index | 7.347 | 2.440 |
| C++ host and index | 7.339 | 2.482 |
| Rust host and index | 7.171 | 2.573 |

Four passes overwrite the same scratch slots. Only the final index is
serialized. This times repeated kernel calls with less startup and first
touch per pass.

## Native size and scope

| Application | Index symbol, B | Linked .text, B | Stripped static executable, B |
|---|---:|---:|---:|
| Generated host and index | 110 | 627,149 | 847,024 |
| C host and emitted index | 110 | 630,093 | 846,968 |
| C++ host and index | 109 | 1,279,779 | 1,609,520 |
| Rust host and index | 137 | 1,006,441 | 1,307,976 |

The generated executable is 56 bytes larger than the handwritten C-host
build. Before linking, the generated host contributed 2,321 bytes of text
sections and its [handwritten adapter](adapter.c) contributed 499 bytes.
The equivalent handwritten C driver contributed 2,817 bytes. Whole-program
sizes include libc, threading support, metadata, alignment and the standard
library code each host reaches. [Linked sizes](sizes.tsv) · [Object text](objects.tsv)

The [host checker](../../Vive/Host.lean) checks the host's sequence of
acquisitions, uses and releases. The [emitter](../../Vive/HostC.lean)
renders those operations and the worker schedule into C. The adapter
implements signal setup, a lock-free stop flag, argument conversion, file
size, clock and allocation operations. Scalar code rendered by the backend,
the native compiler, and the behavior of the POSIX operations are part of
the trusted boundary.

## Native cancellation and failures

In six uninstrumented runs, the test parent waited for the real application
to have four threads, sent SIGINT or SIGTERM, and observed exit status 3.
Every run preserved an existing output index byte for byte and printed no
success metrics. Signal delivery to observed child exit ranged from 512 to
764 microseconds on this host. Shutdown is cooperative at job boundaries.
These measurements give no fixed response-time bound for a job already
executing. [External signal trials](signals.tsv)

The [fault harness](faults.py) links the same host, adapter and index object
code with selected calls redirected to [instrumentation](faults.c). It
assigns an ID to each successful descriptor open, allocation and thread
start, then checks for the corresponding close, free and successful join.
It also checks that worker backing is released after the corresponding
joins. Normal exit, cancellation and injected failures produced balanced
explicit receipts in 22 cases. These include failure at all five application
allocations and all three thread creations, SIGTERM during team startup,
at a child's job boundary and with the parent in a join. The I/O retry
case exercised EINTR and short reads and writes, checking the pointer
offset and byte count of the retry. A real missing output directory and
`/dev/full` exercised open and write errors. [Per-ID receipts](faults.tsv)

Two failure boundaries matter. A short output write followed by EIO left
130 of 260 bytes in the file even though all application resources were
released. Publishing a result atomically would require a different output
operation. Separately, an injected failure of the second valid
`pthread_join` violated the adapter's successful-join premise. The host
exited immediately with status 4, with four backing allocations and two
thread handles still outstanding. That row is recorded separately from
the 22 cases with explicit cleanup.

### A signal just before opening a named pipe

The previous emitter checked for cancellation and then called a blocking
`open`. The FIFO test delivers SIGTERM after that check and confirms that
the host's real signal handler ran before the real `open`. With no peer,
the old process remained in Linux's `wait_for_partner` for the full
500 ms observation on both input and output. It returned cancellation status
3 only when the test opened the other end. The output case held five
allocations during the wait. [Old receipts](before-nonblock/fifo.tsv)

The emitter now opens both batch paths with `O_NONBLOCK`. Under the
same signal schedule the input open succeeds and cleanup closes that
descriptor. The output open returns `ENXIO` because it has no reader,
and cleanup frees all five allocations. Both runs exit 3 without a peer.
Without a signal, the orphan input FIFO fails the sized batch format
check, and the orphan output FIFO returns an ordinary open error. A
ready output reader gets the exact index. A full output pipe returns
`EAGAIN` once and the host exits 1, leaving the pipe contents intact.
All six runs balanced descriptor, allocation and thread receipts.
[FIFO regression](fifo.py) · [Current receipts](fifo.tsv) · [Linux FIFO semantics](https://man7.org/linux/man-pages/man7/fifo.7.html)

The flag addresses the FIFO peer wait on the two descriptors the batch
host opens. Linux can still wait for storage when accessing regular
files or block devices. The program also inherits stdout and its blocking
mode from the caller. No cancellation deadline follows for an arbitrary
filesystem, output sink, or job in progress. The pre-change run and its
raw timing data are retained separately. Both versions produced identical
regular-file input and index bytes. [Linux open semantics](https://man7.org/linux/man-pages/man2/open.2.html) · [Prior benchmark](before-nonblock/timings.tsv)

## Reproduce

From the project root with the pinned Lean toolchain on PATH **after the
system Clang**, run

```sh
python3 bench/host/run.py /tmp/vive-host --cpus 42 44 46 40
python3 bench/host/faults.py /tmp/vive-host
python3 bench/host/fifo.py /tmp/vive-host
```

On October 25, 2026 the [runner](run.py) used four physical cores of a shared
Xeon Platinum 8573C on NUMA node zero. It built release code in separate
translation units, using Clang/Clang++ 18.1.3 and rustc 1.95.0 at O3 for
x86-64-v3. GNU ld 2.42 linked static non-PIE executables with section GC,
with no build ID, ELF interpreter or dynamic dependencies. The 9,136
direct kernel ABI cases passed per implementation. All 24 orders of the
four applications ran once for each worker/pass setting. One-pass and
four-pass settings were interleaved. The uninstrumented performance
executables and the fault-injection binaries are separate builds.
