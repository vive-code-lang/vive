# Where the MPEG-4 recode commands spend time on M5

On a 640×360, 72-picture input, stock FFmpeg took **126.20 ms** to decode and re-encode the stream. The checked Vive command took **193.89 ms**. Yet Vive used **3.90 ms less child CPU** in the median paired comparison. Stock’s decoder and encoder ran concurrently. Across four separately sampled stock runs, those two named threads accrued 152.46–163.30 ms of CPU in 89.63–96.76 ms of elapsed time while both were present. The checked command showed one live thread in every sample. Both commands requested one thread per codec. [Thread observations](m5-threads.tsv) · [Thread summary](m5-threads.json)

On the Linux Xeon host, the two longer inputs took 0.957× and 0.977× stock elapsed time on one core and 1.506× and 1.619× on two physical cores. Linux generated and qualified its own inputs and retained its separate process rows. [Linux affinity study, commands and raw samples](linux/README.md)

Replacing only the serial scheduler object with hand-written C gave paired Vive/C wall ratios of 1.009 at 320×192 and 0.986 at 640×360. Stock finished before both serial implementations in every one of the 48 blocks. [Matched C control, faults and timings](../../../authoring/recode/)

## Complete commands and isolated legs

The two standalone controls use the decoded frames from the actual compressed input. Decode writes YUV420P planes to stdout. Encode reads those planes from a progressive, left-sited, limited-range Y4M file and writes nonseekable Matroska to stdout. Per workload, both decoders wrote identical planes. Both encoders reproduced the complete stock command’s MPEG-4 packet bytes, boundaries, timestamps, duration and stream profile. The three inputs yielded 9, 96 and 72 output pictures, totaling 17,510,727 compressed bytes. [Commands and qualification](m5.json)

Each cell below is the median of 12 invocations of the actual executable. Ratios and differences are paired within blocks. Brackets are the 25th and 75th percentiles of those ratios.

| Input | Command | Stock wall / CPU ms | Vive wall / CPU ms | Vive / stock elapsed [P25, P75] | Vive / stock CPU [P25, P75] |
| --- | --- | ---: | ---: | ---: | ---: |
| 48×32 × 9 | Complete | 12.52 / 4.41 | 12.66 / 3.83 | 0.982 [0.945, 1.051] | 0.857 [0.803, 0.882] |
| | Decode to raw planes | 13.36 / 4.07 | 13.90 / 3.59 | 1.015 [0.952, 1.170] | 0.868 [0.847, 0.934] |
| | Encode decoded planes | 13.42 / 4.03 | 12.42 / 3.37 | 0.932 [0.861, 1.062] | 0.827 [0.806, 0.885] |
| 320×192 × 96 | Complete | 54.35 / 71.18 | 79.92 / 68.17 | 1.500 [1.464, 1.534] | 0.959 [0.949, 0.971] |
| | Decode to raw planes | 39.05 / 32.33 | 40.76 / 29.56 | 1.019 [0.997, 1.067] | 0.910 [0.899, 0.922] |
| | Encode decoded planes | 52.98 / 45.46 | 53.53 / 42.43 | 1.004 [0.994, 1.052] | 0.935 [0.931, 0.939] |
| 640×360 × 72 | Complete | 126.20 / 185.59 | 193.89 / 182.49 | 1.531 [1.520, 1.561] | 0.981 [0.975, 0.991] |
| | Decode to raw planes | 84.27 / 76.93 | 83.00 / 72.73 | 1.003 [0.986, 1.013] | 0.952 [0.935, 0.954] |
| | Encode decoded planes | 122.18 / 116.50 | 123.94 / 112.41 | 0.999 [0.979, 1.010] | 0.963 [0.942, 0.976] |

The full checked command took a paired 27.02 ms more elapsed and 2.92 ms less CPU on medium, and 68.37 ms more elapsed and 3.90 ms less CPU on large. The median sum of the two isolated elapsed differences within each block was +0.79 ms and −0.44 ms, respectively. The standalone legs launch twice, materialize pixels and do extra raw/Y4M I/O. Their absolute times cannot be added to price the codecs inside a single process. The short full command showed no clear elapsed difference in these 12 pairs. [216 raw runs, with separate child user and system CPU](m5.tsv)

## Direct evidence of overlap

For the complete medium and large commands, median aggregate CPU seconds per elapsed second were 1.33/1.47 for stock and 0.85/0.94 for Vive. To identify which workers ran together, a separate observer read Darwin’s cumulative per-thread user and system CPU time from its own child processes using `proc_pidinfo`. It sampled roughly every 4 ms. Each stock run exposed up to six live threads. Its named MPEG-4 decoder and encoder made the following progress between their first and last shared snapshots.

| Large run | Shared elapsed ms | Stock decoder CPU ms | Stock encoder CPU ms | Combined CPU / elapsed | Vive most-active thread CPU / elapsed |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 89.63 | 62.55 | 89.91 | 1.701 | 0.999 |
| 2 | 95.87 | 68.72 | 94.20 | 1.699 | 0.996 |
| 3 | 92.05 | 64.49 | 91.66 | 1.696 | 0.996 |
| 4 | 96.76 | 67.83 | 95.47 | 1.688 | 0.989 |

In the checked processes, that thread accounted for 174.25–182.65 ms of CPU over a 175.03–184.07 ms observed span. Stock’s decoder plus encoder exceeded the shared wall interval by 62.84–67.06 ms across runs. Darwin can update cumulative thread CPU in bursts, so we used the first-to-last shared window, including the full duration of both endpoint snapshots. The short adjacent counter deltas do not establish exact instants of scheduling. The uninstrumented complete-process observations, the long-window thread counters and the two matched standalone controls together show that stock’s overlap accounts for most of the large wall gap on this host. These measurements do not attribute the residual to a particular allocator, host call or CPU frequency. [Observer](threads.py)

## Replay

This is a separate diagnostic for application `a096baad8cf1b459545ac04a481d6772cadd0fe6`, Core `07ba3363cd5da14675a82a273c0977d19c17fa09` and the paired FFmpeg 8.1.1 builds in the original benchmark. The 24-pair official observations and sources are preserved. Both complete commands use their exact release binaries, flags, Matroska input and nonseekable stdout sink. Stock’s standalone decode selects single-threaded rawvideo output and timestamp passthrough. The checked standalone command uses its direct raw-plane writer. [Original timing](../bench-runs/a096baa/bench.json) · [Fixture generator](../bench.py)

The 216 speed observations ran on macOS 26.7.1, Apple M5 Max, at 15:30:38.963–15:30:54.607 UTC on 2026-10-26 including a warmup of every case. Each workload/leg used six stock-first and six Vive-first pairs. The runner shuffled pair and workload order, discarded no timed observations and left CPU placement to macOS. It measured wall from child launch through exit and used `getrusage(RUSAGE_CHILDREN)` deltas for child user/system time. The four pairs of sampled large commands ran separately at 15:31:19.237–15:31:20.570 UTC. The first observer invocation failed to import its local Python module before launching a target. The corrected invocation collected all eight traces. [Timing harness](bench.py)

Prepare the public app and fixtures as described in the [official runner](../bench.py), then run from the repository root.

```sh
python3 ports/ffmpeg/results/recode/diagnostics/bench.py \
  --scratch /tmp/vive-recode-legs --run /tmp/m5.json
python3 ports/ffmpeg/results/recode/diagnostics/threads.py --run /tmp/m5-threads.json
```
