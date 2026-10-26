# Two-worker MPEG-4 recoding on Apple M5 Max

The Xeon study ran the same three command arms on two physical cores and qualified its locally generated media against the Linux stock build. [Linux inputs, timings and replay](linux/README.md)

The two-worker command cut paired wall time by **31.7%** at 320×192 and **33.5%** at 640×360 relative to serial Vive. It finished sooner in all 24 blocks at each size. Against stock FFmpeg, the two-worker command took **1.027×** as long at 320×192 and **1.030×** at 640×360. The medium interval includes equal wall time. The large interval lies just above it. On the nine-picture clip, neither comparison showed a clear change in end-to-end latency.

| Input | Pictures | Stock median (ms) | Serial Vive median (ms) | Two-worker Vive median (ms) | Two-worker / serial, 95% CI | Two-worker / stock, 95% CI |
|---|---:|---:|---:|---:|---|---|
| 48×32 | 9 | 13.279 | 13.215 | 13.373 | 1.015 [0.946, 1.052] | 1.001 [0.973, 1.017] |
| 320×192 | 96 | 53.726 | 80.965 | 54.877 | 0.683 [0.668, 0.694] | 1.027 [0.999, 1.054] |
| 640×360 | 72 | 126.835 | 195.562 | 131.305 | 0.665 [0.654, 0.676] | 1.030 [1.002, 1.045] |

![Median whole-command wall-time ratios with 95% paired confidence intervals. At 320×192 and 640×360, the two-worker runs use about two-thirds of serial Vive wall time and finish close to stock. The short-run intervals include one for both baselines.](wall-ratios.png)

The two-worker program used slightly more child CPU time than serial Vive on the longer clips. Its paired CPU ratios were 1.013 [1.007, 1.015] and 1.007 [1.005, 1.009]. At the same time, its CPU time per wall second rose from 0.864 to 1.282 at 320×192 and from 0.949 to 1.437 at 640×360. That rise is consistent with the decoder and encoder workers overlapping more of their work.

| Input | Stock child CPU median (ms) | Serial child CPU median (ms) | Two-worker child CPU median (ms) | Two-worker / serial wall IQR | Two-worker / stock wall IQR |
|---|---:|---:|---:|---|---|
| 48×32 | 4.605 | 3.941 | 4.012 | [0.875, 1.125] | [0.900, 1.091] |
| 320×192 | 71.698 | 69.209 | 69.895 | [0.660, 0.696] | [0.965, 1.070] |
| 640×360 | 188.255 | 185.320 | 186.504 | [0.647, 0.681] | [0.993, 1.051] |

## Scope and qualification

Each timed process opened the same compressed Matroska input, decoded it, re-encoded it with native MPEG-4 (`-bf 2 -g 12 -q:v 3`), and muxed the result to nonseekable stdout redirected to the null device. Each program requested one thread per codec. The two-worker Vive command ran decoding on a child thread while the caller encoded and muxed. The nine-picture case includes process startup, I/O, scheduling and completion of the clip. Child CPU is the sum of user and system time across the subprocess’s threads. Raw counters, per-order medians, inclusive IQRs and paired bootstrap intervals are recorded for all three arm comparisons. [Process observations](bench.tsv) · [Timing and CPU statistics](bench.json)

Before timing, the stock and checked programs agreed on all 177 output pictures, 17,510,727 compressed packet bytes and 33,751,296 decoded YUV bytes. They also agreed on codec extradata, packet sizes and flags, default and no-fill packet clocks, and every encoder and pre-mux timestamp. On each input the two-worker diagnostic observed two distinct successful worker roles and a joined decoder. It recorded 9, 96 and 72 FIFO handoffs respectively, with the original frame identity preserved at every handoff. Three different frame shells circulated on each input. Diagnostic invocations were outside the timing interval. [Media, handoff and clock evidence](qualification.json)

The decoder emitted its last picture at 333, 3962 and 2840 ms during drain. On the short clip both checked commands received encoder packet PTS 5 after submitting EOF, while stock received it before EOF. All three subsequently received PTS 8 and 7. The complete clocks and packet payloads agreed. [Earlier serial cohort and fixture generation](../../bench-runs/a096baa/README.md)

## Sampling and provenance

The 18 warmups and 216 timed processes ran from 16:09:36.635 to 16:09:54.464 UTC on October 26, 2026. macOS 26.7.1 chose CPU placement on an 18-logical-CPU Apple M5 Max. Each arm and input received two untimed warmups. Every input ran all six arm permutations four times across 24 blocks. The workload order was also randomized within each block.

A ratio is the median of paired wall or child CPU measurements from the same block and input. The reported 95% percentile intervals resample complete blocks 10,000 times within the six arm-order groups. All observations were retained, including a 20.386 ms short two-worker run. The six short two-worker/serial order-specific medians ranged from 0.800 to 1.305. The intervals describe this M5 run and these inputs.

The two-worker source and runtime were `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3`. The serial binary came from the independent `a096baad8cf1b459545ac04a481d6772cadd0fe6` archive. Both used Core compiler `07ba3363cd5da14675a82a273c0977d19c17fa09`. Both linked the same hybrid FFmpeg 8.1.1 build from `0316e1041591dc4266f245edd2f4c2fdbb62d839` plus the image2 close fix `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. The matched stock FFmpeg pin was `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Paired FFmpeg build](../../../io/image2/macos-build.json) · [Build instructions for the opt-in client](../../../../recode/README.md)

## Reproduce

Build the stock, serial public/diagnostic and opt-in public/diagnostic binaries from those releases. Set `--parallel-recode` for the two-worker builds and `--recode-test-hooks` for the diagnostic builds. The program paths below match the verified archives. Fixture preparation uses the same left-sited compressed inputs as the serial benchmark.

```sh
OUT=.research-cache/ffmpeg/recode-bench/regenerated-fixtures
MEDIA=.research-cache/ffmpeg/vive-media-img2dec-close-builtin
RELEASES=.research-cache/ffmpeg/releases
SERIAL=a096baad8cf1b459545ac04a481d6772cadd0fe6
PARALLEL=c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3
python3 ports/ffmpeg/results/recode/bench.py --stock "$MEDIA/stock/ffmpeg" \
  --fixtures "$OUT" --prepare
python3 ports/ffmpeg/results/recode/parallel/bench.py \
  --stock "$MEDIA/stock/ffmpeg" --fixtures "$OUT" \
  --serial "$RELEASES/$SERIAL/public/vive-ffmpeg" \
  --serial-hooks "$RELEASES/$SERIAL/diagnostic/vive-ffmpeg" \
  --parallel "$RELEASES/$PARALLEL/public/vive-ffmpeg" \
  --parallel-hooks "$RELEASES/$PARALLEL/diagnostic/vive-ffmpeg" \
  --parallel-revision "$PARALLEL" --compiler-revision 07ba3363cd5da14675a82a273c0977d19c17fa09 \
  --library-revision 0316e1041591dc4266f245edd2f4c2fdbb62d839 \
  --library-patch-revision ebfb94e4ede324d0a9fa570ef467f38efadcd393 \
  --gate /tmp/parallel-qualification.json --measure /tmp/parallel-bench.json
```

Omit `--measure` for functional qualification alone. [Three-arm runner](../bench.py) · [Regenerate the interval plot](../plot.py)
