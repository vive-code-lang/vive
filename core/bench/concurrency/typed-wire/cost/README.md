# Cost of delegating a live receiver

Every call opens two queues, starts a producer thread, sends a live data receiver through the courier, sends one runtime word through the data queue, receives that word, and joins the thread. The timings include both heap-backed payloads, both channel lifecycles, thread creation, cleanup and joining. Each child checks every returned word. The source issuer was public `d2f9d70f` on x86-64 Linux. Public `500e12b4` returned byte-identical generated C for this example. [Vive source](../delegate_receiver.vive) · [Compiler used for timing](https://github.com/vive-code-lang/vive/commit/d2f9d70fc40af69fa1251bff51778b3c6b34c7a2)

## Complete call

Wall times are medians in microseconds per handoff. Each row uses all 120 paired blocks from the five-arm cohort.

| Logical CPUs available to the process | Vive | C, same Vive provider | Rust | C++ | Empty pthread create/join |
| --- | ---: | ---: | ---: | ---: | ---: |
| One | 26.33 | 26.15 | 21.21 | 20.99 | 13.89 |
| Two, on different physical cores | 36.31 | 36.35 | 37.71 | 36.99 | 36.52 |

The paired wall-time ratios divide Vive by its control in the same block. Brackets give the interquartile range.

| Eligible CPUs | Vive / same-provider C | Vive / Rust | Vive / C++ |
| --- | ---: | ---: | ---: |
| One | 1.009 [0.978, 1.049] | 1.237 [1.205, 1.296] | 1.257 [1.211, 1.319] |
| Two | 1.002 [0.956, 1.051] | 0.959 [0.915, 1.012] | 0.985 [0.939, 1.049] |

With one CPU, both programs using the Vive provider recorded a median of five voluntary and five involuntary context switches per call. Rust and C++ each recorded three of each. With two eligible cores, the median for each arm was one voluntary and zero involuntary switches. The empty thread control alone took 36.52 µs there. This is an end-to-end latency result for a one-shot protocol. Individual queue costs and long-lived worker throughput would require different measurements. [All native samples](samples.tsv)

## Controls

- **C** uses the same two owned buffers, capacity-one queue provider, pthread cancellation settings, worker placement, refusal cleanup and join as the generated program. Both implementations reproduced the same 45 observed calls, including seven kinds of injected failure and 21 immediate successful retries. The comparison checks pointer transfer, allocation/free counts, endpoint closure and the caller’s output word. [Same-provider C](provider_control.c) · [Physical audit](audit.py)
- **Rust** moves a `Vec<Receiver<Vec<u64>>>` through a capacity-one synchronous channel. A scoped producer sends the grant and the input word. The caller receives through the transferred handle and joins the producer. [Rust control](control.rs)
- **C++** moves a `vector<future<vector<uint64_t>>>` through a promise. Each channel in this source sends a single message, so a promise/future pair represents that phase directly. The producer uses `std::thread`. The caller consumes both futures before joining. Rust and C++ use their own standard libraries and are timed on successful calls. [C++ control](control.cpp)
- **Thread only** returns the runtime word through one pthread create/join without opening queues. A separate syscall trace on each of the five final arms observed exactly 13 successful thread creations for 12 warmups and one checked call. [Shared host](host.c)

## Measurements

The host was an Intel Xeon Platinum 8573C. Clang and Clang++ 18.1.3 used `-O3`, and Rust 1.95.0 used `-C opt-level=3 -C panic=abort`. The host and controls were linked once into one executable. Two separate source and output directories produced byte-identical final executables. The first placement allowed logical CPU 38. The second allowed 38 and 40, on different physical cores of the same NUMA node. The operating system placed both threads among the eligible CPUs. Their SMT siblings were left unused by the benchmark. The machine was shared.

Each of the 120 orders of the five implementations ran once at each placement. Placement order alternated between blocks. Each new process ran 12 warmups and 128 timed full calls. Every arm in a block used the same externally generated seed, returned the same digest and wrote the results before the clock stopped. The host recorded monotonic raw elapsed time, total process CPU time and context switches. All 1,200 processes and 153,600 timed calls are included. Across these blocks the median process CPU times in microseconds are shown below.

| Eligible CPUs | Vive | C, same provider | Rust | C++ | Thread only |
| --- | ---: | ---: | ---: | ---: | ---: |
| One | 23.97 | 23.92 | 19.08 | 18.78 | 11.80 |
| Two | 37.96 | 37.80 | 39.92 | 39.28 | 36.17 |

Two earlier cohorts are retained with distinct build provenance. In the four-arm run, single-CPU Vive/Rust/C++ times were 27.80/22.79/22.40 µs. With two eligible cores they were 38.00/39.14/37.96 µs. A separate same-provider run had paired Vive/C medians of 0.999 and 1.004. Together those runs contain 576 processes and 73,728 timed calls. Their Rust compilation used an absolute source path. Rebuilding from a different path changed their binaries, which prompted the relative-path build and the five-arm confirmation above. The original timings remain in their own cohorts. [Timing driver](bench.py) · [Paired summaries](summarize.py)

## Reproduce

Run from `core/` on Linux with the pinned Lean toolchain and the indicated native compilers. Choose two available logical CPUs on separate physical cores in the same NUMA node.

```sh
lake build nativeC
dir=bench/concurrency/typed-wire/cost
out=$(mktemp -d)
"$dir/build.sh" "$out"
python3 "$dir/audit.py" "$out"
python3 "$dir/bench.py" "$out/with-hand" "$out/rows.jsonl" --cpus 38,40
python3 "$dir/summarize.py" "$out/rows.jsonl" "$out/results.json"
```

To reconstruct the published tables without running timings, pass `samples.tsv` to `summarize.py`. Its default is the final five-arm cohort. Use `--arms languages` and `--arms provider` select the two earlier cohorts. It also reports the nonparametric sign interval from the 49th and 72nd sorted paired observations for the final 120 blocks.

## Standalone executable sizes

Each implementation also has its own stripped x86-64 Linux executable. A common command-line driver parses a runtime word, runs one complete handoff, checks the result, and prints it. The timed five-arm executable contains every implementation. Its size would answer a different question.

| Optimization and linking | Vive | C, same provider | Rust | C++ |
| --- | ---: | ---: | ---: | ---: |
| Speed, system libraries | 14,640 B | 14,640 B | 406,424 B | 31,344 B |
| Speed, static | 847,384 B | 847,384 B | 1,324,712 B | 941,640 B |
| Size, system libraries | 14,640 B | 14,640 B | 394,136 B | 27,264 B |
| Size, static | 847,384 B | 847,384 B | 1,316,520 B | 941,640 B |

The system-linked Vive and C executables depend directly on `libc.so.6`. The C++ executable also depends on `libstdc++.so.6` and `libgcc_s.so.1`. The Rust static library contributes its standard library to the executable and the ELF declares its remaining system dependencies. System-linked file sizes exclude those shared libraries. In the speed builds, the system-linked Vive and C `.text` sections occupy 2,317 and 2,381 bytes. Targeting size brings them to 1,946 and 1,836 bytes. ELF alignment leaves the two file sizes equal within each linking profile. [Text sections, file sizes and direct dependencies](sizes.tsv)

These standalone builds used the public `500e12b4` source compiler. Speed uses Clang `-O3` and Rust optimization level 3. Size uses Clang `-Os` and Rust level `s`. Each link strips symbols and discards unused sections. Each of the 16 images returned 0, 17 and the maximum unsigned 64-bit word. A repeat from a different source and output directory produced 16 byte-identical images. The eight static images have no ELF interpreter or declared shared-library dependency. No shared object was opened in the separate traced handoff for any static image. GNU ld issued its standard glibc resolver and user-lookup warnings while linking the Rust static library. [Standalone driver](standalone.c) · [Build and run](size.py)

From `core/`, run `python3 bench/concurrency/typed-wire/cost/size.py /tmp/vive-handoff-size`.
