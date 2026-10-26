# MPEG-4 recoding with one or two physical CPU cores

On an Intel Xeon Platinum 8573C, the checked command finished slightly sooner than stock FFmpeg when both were restricted to one logical CPU. With access to a second physical core, stock finished sooner. For the large input, stock’s median elapsed time fell from 260.99 to 160.29 ms. The checked command took 253.57 and 258.86 ms. Stock’s two-core runs used a median 1.69 CPUs per elapsed second on large, while the checked command used 1.00. [Raw process observations](rows.tsv) · [Full statistics](summary.json)

| Input | Allowed CPUs | Stock wall ms | Vive wall ms | Vive / stock wall [P25, P75] | Vive / stock child CPU [P25, P75] |
| --- | --- | ---: | ---: | ---: | ---: |
| 320×192 × 96 | 72 | 99.49 | 94.71 | 0.957 [0.934, 0.980] | 0.957 [0.935, 0.980] |
| 320×192 × 96 | 72, 74 | 62.96 | 94.41 | 1.506 [1.120, 1.575] | 0.920 [0.900, 0.951] |
| 640×360 × 72 | 72 | 260.99 | 253.57 | 0.977 [0.958, 0.986] | 0.977 [0.958, 0.986] |
| 640×360 × 72 | 72, 74 | 160.29 | 258.86 | 1.619 [1.571, 1.664] | 0.960 [0.923, 0.985] |

Ratios are medians of the 24 matched process pairs at each affinity. On medium, stock’s two-core times ranged from 57.54 to 105.52 ms. In six rounds stock spent at least 90% as long with access to two cores as it did with one core. These slower runs cluster in blocks 13–20. Host contention and exact scheduling were not recorded during the timed runs, so that spread remains unexplained. Every row is retained. On large, the middle half of the two-core ratios was 1.571–1.664.

Both codec commands requested one decoder and one encoder thread. The stock tool can run those stages concurrently. Three separate stock runs sampled up to six threads. The named decoder and encoder accumulated CPU ticks and were observed on logical CPUs 72 and 74. Five runs captured the launching `taskset` process on another CPU before it installed the mask. Every sampled media thread reported a CPU in the requested mask. Three checked runs exposed at most one live thread at a time. Linux records each thread’s last CPU and cumulative ticks at 100 Hz. The observer slept 2 ms between reads and could miss the end of a short-lived thread. These observations and the affinity intervention support overlap as a contributor to the elapsed difference. The samples do not establish exact intervals of simultaneous execution. [Six untimed role traces](roles.json) · [M5 shared-lifetime study](../README.md)

## Measurement and source

All four combinations of executable and affinity ran in each block. Each of the 24 permutations occurred once per workload. A seeded shuffle interleaved inputs and determined arm order. The runner first warmed each combination once. Elapsed time includes spawning `taskset`, setting affinity, replacing it with the media binary and waiting for exit. CPU time is the sequential child’s user plus system time from `getrusage`. Both complete commands wrote nonseekable Matroska stdout to the null device. CPUs 72 and 74 are physical cores 36 and 37 on socket 0, NUMA node 1. Their SMT siblings 73 and 75 were reserved. [Topology, pins, toolchain and full run metadata](metadata.json)

The checked executable used application `a096baad8cf1b459545ac04a481d6772cadd0fe6` and Core `07ba3363cd5da14675a82a273c0977d19c17fa09`. Stock FFmpeg 8.1.1 and the libraries linked with the checked client use upstream `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The patched build includes the image2 post-open cleanup and twelve previously built checked callbacks. The callback archives used their own recorded Core revision. The host ran Linux 6.2.0-1019-azure x86-64, glibc 2.39, Python 3.12.13 and Ubuntu Clang 18.1.3. [Checked same-host qualification](../../checked/README.md)

Linux generated its own progressive YUV420P Matroska inputs. The stock, checked release and diagnostic clients qualified on 9, 96 and 72 pictures before timing. Public output matched the same-host stock stream, packet boundaries, payload bytes, presentation/decode clocks and decoded planes. The two timed inputs produced 4,568,193 and 12,934,530 MPEG-4 payload bytes. The short input was qualified only. The four optional revision fields left empty by that qualification command are preserved. Application, compiler and upstream identities come from the Linux build/run receipt. A missing Python helper interrupted the first fixture preparation, before any measurements. [Fixture manifest](fixtures.json) · [Full stream, packet, drain and pixel qualification](qualification.json)

The ordered TSV, fixture manifest and qualification JSON are byte-identical to the files delivered by the Linux run owner. Role snapshots, return codes and stderr are also preserved. The archived binary and fixture paths in the role command lines and metadata were replaced by `$STOCK`, `$PUBLIC`, `$DIAGNOSTIC` and `$FIXTURES`. These labels change no timing or role observation. Metadata’s row-file modification time is recorded separately from the timed window, whose endpoints were not captured.

## Replay

Point `STOCK`, `PUBLIC` and `DIAGNOSTIC` at the stock FFmpeg, public Vive and diagnostic Vive executable files built from the revisions above. The stock ffprobe must sit alongside stock FFmpeg. Set `SCRATCH` to a fresh directory. Choose two logical CPU IDs on separate physical cores in your permitted cpuset. The recorded run used `FIRST=72` and `SECOND=74`.

```sh
REC=ports/ffmpeg/results/recode
AFF="$REC/diagnostics/linux/affinity.py"
mkdir -p "$SCRATCH"
python3 "$REC/bench.py" --stock "$STOCK" --fixtures "$SCRATCH/fixtures" --prepare
python3 "$REC/bench.py" --stock "$STOCK" --vive "$PUBLIC" --hooks "$DIAGNOSTIC" \
  --fixtures "$SCRATCH/fixtures" --captures "$SCRATCH/captures" --qualify "$SCRATCH/qualification.json"
python3 "$AFF" measure --stock "$STOCK" --public "$PUBLIC" --fixtures "$SCRATCH/fixtures" \
  --one-cpu "$FIRST" --second-cpu "$SECOND" --output "$SCRATCH/rows.tsv"
python3 "$AFF" roles --stock "$STOCK" --public "$PUBLIC" --fixtures "$SCRATCH/fixtures" \
  --one-cpu "$FIRST" --second-cpu "$SECOND" --output "$SCRATCH/roles.json"
python3 "$AFF" summary "$SCRATCH/rows.tsv"
```

The portable runner reproduces the archived arm orders from seed 20261030 and reuses the archived fixture generator’s exact `command` function. Its offline `summary` mode checks all 192 row positions against that schedule and computes the inclusive quartiles. The Linux run owner and a separate statistics reviewer reconciled the published rows. [Replay and analysis](affinity.py)
