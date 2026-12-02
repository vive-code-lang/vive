# Durable key-value service

This study compares the [Vive service](../../../examples/durable-kv/) with independent [C++20](service.cpp) and [Rust](service.rs) implementations. It asks how the complete services compare on checked application builds, executable size, peak memory, TCP latency and throughput. Every successful mutation requires an append and `fsync`. Run on a filesystem representative of the intended deployment and report that choice with the results.

## Run

Build the package compiler with `cd core && lake build packageCore`. From the repository root, run the following with Python 3.11+, Clang C/C++ and Rust available.

```sh
./benchmarks/bench study durable-kv -- --out /tmp/kv-results --data-dir /path/on/durable/storage
```

To compare two Vive revisions, build the earlier one, then add `--arms vive --against /tmp/earlier/bin/vive` to the later run. Each binary reads the other’s journal. Timed blocks alternate their order on identical requests. Build times come from each revision’s own run.

For separate stages, use the same driver directly.

```sh
python3 benchmarks/studies/durable_kv/run.py --out /tmp/kv-results --mode build
python3 benchmarks/studies/durable_kv/run.py --out /tmp/kv-results --built /tmp/kv-results --mode check
python3 benchmarks/studies/durable_kv/run.py --out /tmp/kv-results --built /tmp/kv-results --mode run
```

Choose `--data-dir` for either execution stage. By default, temporary journals live on the output filesystem. `--mode run` measures the selected services and verifies each timed workload. Run `check` as well for independent conformance and fault tests. `--arms vive clang rust` selects implementations. `--cc`, `--cxx`, `--rustc`, `--package`, `--workers`, `--blocks`, `--build-rounds`, `--workloads`, `--get`, `--put`, `--mixed`, `--keys`, `--bytes` and `--seed` control the experiment. The first fresh binaries are saved under `bin/`.

To test separate compilation, remove the library sources before building the service.

```sh
python3 benchmarks/studies/durable_kv/run.py --mode check --arms vive --prebuilt-deps --out /tmp/kv-packed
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

These timings include loopback transport, client and server scheduling, contention and filesystem behavior. Process exit and torn-write simulations do not establish survival of sudden power loss or production database parity.
