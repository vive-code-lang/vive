# Durable key-value service

This study compares the [Vive service](../../../examples/durable-kv/) with independent [C++20](service.cpp) and [Rust](service.rs) implementations. It asks how the complete services compare on checked application builds, executable size, peak memory, TCP latency and throughput. Every successful mutation requires an append and `fsync`. Run on a filesystem representative of the intended deployment and report that choice with the results.

## Run

Start at the repository root with Python 3.11+, the [pinned Lean toolchain](../../../core/README.md#try-it), Clang, clang++ and rustc. Check wire compatibility and recovery first.

```sh
(cd core && lake build packageCore)
./benchmarks/bench study durable-kv -- --mode check --out /tmp/kv-check
```

A successful run writes `correctness.json` and one server per language in `bin/`. The checks deliberately cause rejected requests, corrupt journals and an I/O error. Check the driver's exit status and the receipt for the outcome of each test.

For the full comparison, choose a new results directory and replace the data path below with a directory on the filesystem you want to measure. The driver creates temporary journals there.

```sh
./benchmarks/bench study durable-kv -- --out /tmp/kv-results --data-dir /path/on/durable/storage
```

### Separate builds from service measurements

Reuse the first unedited binaries from a build when repeating conformance or timing on the same host.

```sh
./benchmarks/bench study durable-kv -- --out /tmp/kv-results --mode build
./benchmarks/bench study durable-kv -- --out /tmp/kv-results --built /tmp/kv-results --mode check
./benchmarks/bench study durable-kv -- --out /tmp/kv-results --built /tmp/kv-results --mode run
```

Choose `--data-dir` for either execution stage. By default, temporary journals live on the output filesystem. `--mode run` measures the selected services and verifies each timed workload. Run `check` as well for independent conformance and fault tests. `--workers` sets the client and server concurrency. `--workloads get put mixed` selects the request patterns. See `./benchmarks/bench study durable-kv -- --help` for trace size, compiler and repetition options.

For two Vive revisions, run `--mode build --arms vive --out /tmp/earlier` in the earlier checkout. In the later checkout, run the full comparison with `--arms vive --against /tmp/earlier/bin/vive` and a fresh output directory. Each binary reads the other’s journal. Timed blocks alternate the binaries on identical requests. Compare build times from the two separate `builds.json` files.

### Test binary package dependencies

To exercise a consumer of source-free libraries, let the driver pack the dependencies in a disposable tree.

```sh
./benchmarks/bench study durable-kv -- --mode check --arms vive --prebuilt-deps --out /tmp/kv-packed
```

The driver packs wire, index and journal without optional body summaries. It deletes each disposable source copy before building its consumer. The final link reads the three `.vpkg` files with an empty build cache. Packing is outside the build clock. `--mode check` builds each arm once when you omit `--built`.

## Comparable work

All three services accept `JOURNAL PORT WORKERS` and print the selected loopback port. Port 0 requests a free port. Each worker handles one persistent connection at a time. The main thread counts as a worker. Idle and partially received requests allow shutdown. One mutex protects the index and journal commit. A successful update or deletion of a present key appends the complete record and syncs the file before acknowledgment. Each record contains the original header, its bitwise inverse, the key and value, and an IEEE CRC32 checksum. On startup the service takes an exclusive lock, syncs the file and its parent and replays the journal. The controls use standard-library hash maps with owned string keys and byte-vector values. Lookups borrow the request key and return the payload through reusable worker storage.

The [Python oracle](correctness.py) exercises empty, maximum-size and Unicode keys including NUL, binary values, refused requests and incomplete network input. It orders concurrent writes to shared and distinct keys by their acknowledged revisions, checks all resulting rows and compares the journal byte for byte with a reconstruction using `zlib.crc32`. Each implementation must reopen and extend each producer's journal after an acknowledged write followed by SIGKILL. The suite checks torn-record repair, preservation of corrupt journals, lock and bind conflicts, invalid arguments and STOP with idle or partially occupied workers.

One separate process per implementation loads a [test-only probe](sync_probe.c). It observes successful file and directory synchronization, then injects EIO on a later commit. The check expects a server error, cancellation of other workers and unsuccessful process exit. It does not presume whether an unacknowledged record would survive a power outage. The timed services do not load the probe.

## Measurement and receipts

- `all.json` or the selected mode's JSON records the command settings, process platform, CPU, filesystem, Git revision if available and product paths. Specify a fresh output directory for each experiment.
- `builds.json` gives per-command wall time, executable bytes, memory, tool versions and medians across three build rounds. Each round uses disposable source copies and a fresh Vive package cache. It executes a fresh build, repeats the unchanged command, then edits one function and rebuilds. The edit changes the receive poll interval from 100 to 101 ms. In the controls the same helper also polls the listener. Timed servers come from the first unedited build. The standalone C++ and Rust commands recompile the single translation unit on every invocation. The Vive command can reuse admitted procedures, objects and the product. The language toolchains are already built. OS caches remain uncontrolled. Raw stdout and stderr are retained.
- `peak_rss_bytes` uses the native [wait4 launcher](../../native/rss_launcher.c). For a build, this is an OS high-water mark whose treatment of descendants varies by host. `sampled_group_peak_bytes` sums concurrent compiler RSS observations, excluding the launcher, using `ps` with a 50 ms pause between samples. Sampling can miss short peaks and double-count shared pages. For a server, the high-water mark covers one native process and all its workers through exit.
- `correctness.json` records concurrent requests in revision order, cross-language recovery, corruption and simulated error outcomes.
- `runtime.json` contains per-block results and medians of the block statistics. The default six blocks use every ordering of three implementations. Each arm replays the same seeded 256-key journal, with 128-byte values. Clients partition the keys and warm every key before timing. One and four concurrent clients each run 2,048 GET hits, 128 durable PUT replacements or 512 mixed requests with one PUT every eight requests. The workloads use separate server processes. Startup to the port announcement and STOP to process exit are separate measurements.
- `samples.jsonl.gz` retains every worker's latency samples, revisions and timed interval. The [native client](client.c) measures each round trip from the first request write through receipt of the full response with a monotonic clock. There is one outstanding request per connection. Throughput divides total requests by the interval from the earliest start to the last response. Block p50 is the median of pooled request latencies. Block p95 uses nearest rank. All payloads, revisions and the complete committed journal are checked outside the timed loop.

These timings include loopback transport, client and server scheduling, contention and filesystem behavior. The recovery checks cover process termination and torn writes with the kernel still running. See the [M5 and Xeon comparison](../../results/2026-11-22-cpu/README.md) for a complete measured example, or the [KV authoring study](../kv_authoring/README.md) to use this service as an editing task.
