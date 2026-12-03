# CPU applications on M5 Max and Xeon

Vive ran the [four-package key-value server](../../../examples/durable-kv/README.md) and the FFmpeg 8.1.1 software suite on both machines. Server throughput was close to the controls on Xeon. Compiling the service from scratch cost more time and memory than either control. V360 followed by MPEG-4 encoding used 27–28% less CPU time than the previous Vive build with native dispatch. Stock FFmpeg still finished sooner.

## Server runtime

Median requests per second across six blocks. Each block compares Surface, Clang C++20 and Rust on identical request streams. One mutex protects the string index and journal. Each successful mutation appends a record and calls `fsync` before acknowledgment. A GET borrows the stored field and copies it into the worker's reply buffer. MIXED uses one PUT per eight requests.

| Host | Clients | Workload | Vive | Clang C++ | Rust |
|---|---|---|---|---|---|
| M5 | 1 | GET | 50,499 | 58,889 | 52,002 |
| M5 | 1 | PUT | 17,597 | 20,356 | 18,905 |
| M5 | 1 | MIXED | 43,645 | 42,079 | 34,498 |
| M5 | 4 | GET | 139,278 | 129,711 | 131,493 |
| M5 | 4 | PUT | 30,059 | 29,691 | 32,493 |
| M5 | 4 | MIXED | 88,999 | 70,431 | 82,028 |
| Xeon | 1 | GET | 29,958 | 30,789 | 29,299 |
| Xeon | 1 | PUT | 194 | 193 | 194 |
| Xeon | 1 | MIXED | 1,460 | 1,481 | 1,445 |
| Xeon | 4 | GET | 116,728 | 119,729 | 115,216 |
| Xeon | 4 | PUT | 191 | 192 | 190 |
| Xeon | 4 | MIXED | 1,499 | 1,500 | 1,491 |

The Xeon used an ext4 volume where one durable PUT took about 5 ms. Additional clients contended for that same serialized write. GET throughput scaled with clients. On the Mac's APFS volume, PUT took tens of microseconds. The ordering of the three programs varied by workload and between runs under different machine loads. Compare languages on the same host.

<details>
<summary>Median and 95th percentile round-trip latency in microseconds</summary>

Each pair gives the medians of the six block p50 and p95 values.

| Host | Clients | Workload | Vive | Clang C++ | Rust |
|---|---|---|---|---|---|
| M5 | 1 | GET | 17.0 / 31.0 | 16.0 / 24.5 | 17.0 / 30.0 |
| M5 | 1 | PUT | 51.5 / 86.0 | 47.0 / 70.5 | 51.0 / 75.5 |
| M5 | 1 | MIXED | 18.0 / 57.0 | 19.5 / 57.0 | 22.5 / 68.5 |
| M5 | 4 | GET | 26.5 / 42.0 | 27.5 / 52.5 | 28.0 / 47.0 |
| M5 | 4 | PUT | 126.5 / 178.5 | 121.2 / 214.5 | 116.0 / 177.0 |
| M5 | 4 | MIXED | 36.5 / 86.5 | 48.5 / 123.5 | 40.5 / 96.0 |
| Xeon | 1 | GET | 32.6 / 38.0 | 32.1 / 37.0 | 33.4 / 38.5 |
| Xeon | 1 | PUT | 5,003.8 / 5,942.2 | 5,021.6 / 6,204.3 | 5,028.4 / 5,822.5 |
| Xeon | 1 | MIXED | 34.6 / 5,149.9 | 34.3 / 5,083.2 | 34.7 / 5,196.7 |
| Xeon | 4 | GET | 33.1 / 38.3 | 32.7 / 37.3 | 33.7 / 39.1 |
| Xeon | 4 | PUT | 20,210.8 / 36,155.8 | 20,075.1 / 45,087.2 | 20,274.8 / 45,621.8 |
| Xeon | 4 | MIXED | 38.3 / 10,169.4 | 37.6 / 10,219.9 | 37.8 / 10,205.4 |

</details>

## Application build, rebuild and memory

The compiler toolchains were already built. Each of three rounds starts from fresh application sources and an empty Vive cache, repeats the command unchanged, then edits the receive polling interval in one function. All three services use release builds without ThinLTO. The C++ and Rust commands each compile a single translation unit on every invocation. They do not use a build cache.

| Host | Service | Fresh ms | Edit ms | Unchanged ms | Fresh group MiB | Edit group MiB | Executable bytes | 4-client GET process MiB |
|---|---|---|---|---|---|---|---|---|
| M5 | Vive | 1,310 | 573 | 78 | 788.1 | 199.3 | 78,968 | 2.56 |
| M5 | C++ | 914 | 875 | 679 | 151.7 | 147.3 | 58,432 | 1.75 |
| M5 | Rust | 291 | 279 | 286 | 151.2 | 129.9 | 547,728 | 1.98 |
| Xeon | Vive | 2,168 | 984 | 83 | 1,935.0 | 260.8 | 59,568 | 1.50 |
| Xeon | C++ | 1,156 | 1,178 | 1,200 | 221.0 | 221.2 | 39,744 | 3.00 |
| Xeon | Rust | 384 | 375 | 382 | 150.0 | 148.9 | 3,775,008 | 1.50 |

The first build checks 450 procedures including the selected standard libraries and emits 29 objects. Repeating it emits and links nothing. Editing the receiver rechecks one procedure and recompiles one object. A separate conformance run deleted the wire, index and journal sources and used their archives without optional body summaries. The service built 15 objects and passed again.

Group memory sums process RSS sampled every 50 ms. It can double-count shared pages and miss short peaks. The last column measures the running server alone. Executable sizes are as linked with each toolchain's default runtime linkage and symbols. They exclude shared libraries.

In a separate 12-pair M5 experiment, [batching native emission and reducing compiler inputs](https://github.com/vive-code-lang/vive/commit/19ddee6493) reduced median within-pair build time by 23.5% fresh and 13.4% after an edit. The unchanged build showed no clear improvement. These development trials ran under concurrent load. The paired logs use `m11` for the candidate and `control` for the same application before the driver change.

## FFmpeg runtime

The [replay](../../studies/ffmpeg/registered.py) predecodes 300 frames from `crew_cif.nal`, projects each frame from 352 × 288 to 320 × 240, and encodes MPEG-4 with B pictures. The previous product comes from the [November 18 build](https://github.com/vive-code-lang/vive/blob/d161f5d862cdea03be034791f126c42e75336352/ports/ffmpeg/checkpoints/2026-11-18/combined-988.md). All three streams matched byte for byte **within each row**.

Times are six-round medians of FFmpeg's internal transcode clock. CPU sums user and system time. Wall is elapsed time. The ratios compare the Vive median to stock. Portable sets FFmpeg's `-cpuflags 0`. Clang can still vectorize portable code.

| Host | Dispatch | Bytes | Stock CPU ms | Previous CPU ms | Vive CPU ms | CPU reduction | CPU / stock | Wall / stock |
|---|---|---|---|---|---|---|---|---|
| M5 | native | 944,977 | 249.0 | 465.0 | 334.0 | 28.2% | 1.34× | 1.34× |
| M5 | portable | 945,616 | 365.5 | 1,259.5 | 454.0 | 64.0% | 1.24× | 1.21× |
| Xeon | native | 944,572 | 388.5 | 782.0 | 567.5 | 27.4% | 1.46× | 1.60× |
| Xeon | portable | 945,639 | 791.5 | 3,587.0 | 1,300.5 | 63.7% | 1.64× | 1.67× |

The changes include portable packed lane operations, checked row windows, complete-block transforms and compiling the motion workers with their caller. The combined comparison measures their joint effect. It cannot assign a gain to any individual pass.

### One motion score in isolation

The [motion package study](../../studies/core/compiler_exports/packages.py) uses 64 combinations of block position and interpolation direction. The first three columns are runtime per score over five rounds. The others measure a fresh separate build and a one-helper edit, including the peak process RSS from the native launcher. Only one body needed checking after the edit. Two objects rebuilt because the caller included that helper.

| Host | Whole ns | Separate ns | ThinLTO ns | Cold ms | Edit ms | Cold MiB | Edit MiB |
|---|---|---|---|---|---|---|---|
| M5 | 14.8 | 17.0 | 16.4 | 358 | 304 | 71.0 | 69.8 |
| Xeon | 86.4 | 86.6 | 58.1 | 459 | 445 | 101.2 | 102.8 |

## What passed

- The [CPU release clients](../../../docs/spec/CPU.md) and 62 Core, library and package clients exited 0 on both hosts. The proof audit checked 11,437 public theorem declarations. The Lean model covers only the operations represented in it.
- Surface ran 3,106 tests on the Mac with 38 Linux-only skips. All 38 passed on Linux in three runs after the orphan cleanup test switched to a process descriptor. The Mac also passed 270 paired fixtures, 23 bounded oracle inputs, 58 native storage programs and four Rust host inputs. An initial full-width counter launch timed out under load. The isolated counter and unchanged full suite passed on rerun.
- The 16-program seeded corpus produced 4,384 inputs per executor per host. Reference, instrumented optimized C and the instrumented foreign path matched the independent model. Live LLDB and GDB followed calls through imports. The intentional UBSan diagnostic names the Vive arithmetic line. Chromium passed all 16 reference-reader scenarios.
- All nine combinations of journal producer and reader passed on each host, including recovery after SIGKILL. The checks also covered malformed input, concurrent commits, torn records, corruption, exclusive locks and an injected synchronization error. Sudden power loss remains untested.
- Stock and Vive each passed 5,392 upstream software FATE targets on M5 and 5,395 on Xeon. There were zero differences. The hardware target was unselected. Both builds preserved the stock registries. Vive also registers the explicit `vp8_vive` decoder. The combined product still contains upstream C and assembly.

## Reproduce

Use the [service driver](../../studies/durable_kv/README.md) with its default six runtime blocks and three build rounds. Select the filesystem explicitly on Linux. The [FFmpeg study](../../studies/ffmpeg/README.md) accepts paths to the three products and FATE samples. Run the commands from the repo root, substituting local paths.

```sh
python3 benchmarks/studies/durable_kv/run.py --out /tmp/server --data-dir "$JOURNALS"
python3 benchmarks/studies/durable_kv/run.py --mode check --arms vive --prebuilt-deps --out /tmp/packed
python3 benchmarks/studies/core/compiler_exports/packages.py --motion --rounds 5 --output /tmp/motion.json
python3 benchmarks/studies/ffmpeg/run.py v360-mpeg4 --warmups 1 --rounds 6 --rss-control \
  --input crew="$SAMPLES/h264/crew_cif.nal" --arm stock="$STOCK/ffmpeg" \
  --arm before="$BEFORE/ffmpeg" --arm checked="$VIVE/ffmpeg" --artifacts /tmp/transcode
```

The [immutable receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/vive-cpu-20261122.tar.gz) include each arm and block, raw per-client samples, target verdicts, tool versions and the initial failed checks. Restore the `m5/` and `xeon/` directories here with `python3 scripts/artifacts.py restore cpu-applications-20261122 --from release`.

The paired FFmpeg builds and source-free service used `d161f5d862`. [Draft 340, contract 352](../../../docs/spec/CPU.md) reviews `709b83b311`, which also admits multiple retained numeric queries. The application clocks used `b5e960ea5c` on Xeon and `9de19a16cd` on M5. Only the Linux process test changed between these two revisions. Toolchains were Apple Clang 21 and Rust 1.96 on M5 Max, and Clang 18.1 and Rust 1.88 on Xeon Platinum 8573C.
