# Historical Vive performance

The suite compares **477 native kernels on 2,113 inputs** across Apple M5 Max and Intel Xeon Platinum 8573C. Both hosts ran pre-unification Vive, post-unification Vive, Clang C++ and Rust. The complete ledger reports every paired comparison and links slower cases to their investigation. [Complete native comparison](native-catalog/README.md) · [Cost of running the suite](workflow/README.md)

## Original native matrix

This study compares 445 native kernels on 1,633 bounded inputs. Each input runs through the pre-unification Core compiler, the post-unification compiler, Clang C++ and Rust. It also retains the original measurement boundaries for work on allocation, compiler cost, code size, Wasm, agent authoring, database queries and registered FFmpeg products. [Historical source inventory](../../HISTORY.md)

## Run a case

From the Vive checkout, set `before` and `after` to clean checkouts of the compiler revisions listed below. The first command compiles one packet kernel and checks all four outputs before timing it. The second uses the compiled products for a longer paired run.

```sh
./benchmarks/bench run pcm-s16le-copy --before "$before" --after "$after" --quick --out /tmp/vive-pcm
./benchmarks/bench run pcm-s16le-copy --built /tmp/vive-pcm --blocks 24 --seed 71 --out /tmp/vive-pcm-repeat
./benchmarks/bench report /tmp/vive-pcm-repeat/results.json
./benchmarks/bench coverage --area stdlib
./benchmarks/bench study ffmpeg-amv-resample-events --help
```

## Coverage

The audit covers 7,168 reachable commits, including 6,036 public ancestors of the audit tip, 5,313 distinct structured Git blobs across 3,153 historical paths, and 5,510 Markdown blobs. The coverage view identifies records that describe conformance, an acceptance target or work without a performance measurement. The catalog keeps them visible with their evidence limits. [Audit method and source families](../../HISTORY.md)

| Native module | Kernels | Inputs |
|---|---:|---:|
| `core/optimizer` | 25 | 35 |
| `core/runtime` | 7 | 20 |
| `ports/defradb` | 11 | 23 |
| `ports/ffmpeg/audio` | 26 | 77 |
| `ports/ffmpeg/avutil` | 8 | 32 |
| `ports/ffmpeg/formats` | 49 | 81 |
| `ports/ffmpeg/swscale` | 3 | 10 |
| `ports/ffmpeg/video` | 48 | 134 |
| `stdlib/hash` | 43 | 288 |
| `stdlib/ordered` | 14 | 30 |
| `stdlib/primitives` | 49 | 187 |
| `stdlib/queues` | 68 | 416 |
| `stdlib/slices` | 48 | 172 |
| `stdlib/vectors` | 45 | 127 |
| `surface` | 1 | 1 |
| **Total** | **445** | **1,633** |

## Comparison

The pre-unification compiler is [b5df8260c](https://github.com/vive-code-lang/vive/commit/b5df8260c36f9208b1617c1a51c9fc84aace0bed). The post compiler is [c6014b6e7](https://github.com/vive-code-lang/vive/commit/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd). Its Core tree matches the completed unification at [36e7c6ace](https://github.com/vive-code-lang/vive/commit/36e7c6ace874c240f31e1272ac0de68084c01165). The portable inputs and stock runner come from [4d6d3a517](https://github.com/vive-code-lang/vive/commit/4d6d3a51776bf1dd6ceb1562a39873acda751c71).

The Apple M5 Max run uses Apple Clang 21 and Rust 1.96. The Intel Xeon Platinum 8573C run uses Clang 18.1.3 and Rust 1.88.0. The Xeon timing driver is pinned to logical CPU 84. macOS schedules the M5 driver. A case validates the output or refusal, state and checksum declared by its kernel. Two independently seeded sweeps use eight balanced paired blocks each and a 1 ms target for the fastest arm.

A ratio above one means that post-unification Vive took longer. The 5% screen requires the median in each sweep to exceed 1.05 and both paired 95% lower bounds to exceed one. The corresponding faster screen uses the reciprocal and upper bounds. A case outside either screen remains unresolved at this sample size. Machine code, full output and controlled variants distinguish compiler changes, longstanding baseline gaps and placement-sensitive measurements.

```sh
./benchmarks/bench prepare --before "$before" --after "$after" --jobs 16 --out /tmp/vive-inputs
./benchmarks/bench check --prepared /tmp/vive-inputs --jobs 16 --out /tmp/vive-built
for seed in 20261102 7112026; do
  ./benchmarks/bench run --built /tmp/vive-built --blocks 8 --sample-ms 1 --seed "$seed" --out "/tmp/vive-stock-$seed"
done
python3 benchmarks/results/2026-11-02-history/replay.py pcm-linear-maps pcm-daud-maps \
  --built /tmp/vive-built --out /tmp/vive-pcm-controls --cycles 4 --sample-ms 2
```

Use `--cpu` on Linux to reproduce a pinned run. The replay script builds and qualifies the generated-C variants against the same prepared inputs and ABI. The placement experiments allocate matched buffers explicitly. [PCM maps](diagnostics/pcm-maps.md) · [WavPack clipping](diagnostics/wavpack-clip.md) · [Slice diagnostics](diagnostics/slices.md)

## Measured results

All 1,633 inputs passed their four-arm qualification on both machines. Each of the four timed sweeps returned 1,633 successful results. The raw cohorts contain 209,024 arm observations. Of 2,129 repeatable slower host/input/baseline comparisons, 2,125 link to GitHub work and four were explained by matched placement controls. Each row includes both seed medians and its evidence. [Issue handoff](issues.md)

| Host | Baseline for post Vive | Faster | Slower | Mixed | Unresolved |
|---|---|---:|---:|---:|---:|
| M5 Max | Pre-unification Vive | 16 | 19 | 3 | 1595 |
| M5 Max | Clang C++ | 724 | 320 | 0 | 589 |
| M5 Max | Rust | 420 | 498 | 1 | 714 |
| Xeon 8573C | Pre-unification Vive | 24 | 53 | 2 | 1554 |
| Xeon 8573C | Clang C++ | 783 | 551 | 1 | 298 |
| Xeon 8573C | Rust | 531 | 688 | 0 | 414 |

Each input counts once. The different input families and measurement units make workload mix important when interpreting these counts. The [paired table](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/measurements/paired.tsv.gz) retains both seeds and confidence intervals for every case, host and baseline. The [per-sweep table](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/measurements/matrix.tsv.gz) retains native time per declared unit. The [machine-code inventory for M5](diagnostics/objects-m5.json) found 390 unchanged and 55 changed kernels. The [Xeon inventory](diagnostics/objects-xeon.json) found 388 unchanged and 57 changed kernels.

Preparing all portable inputs from the built Core issuers took 10 seconds. Native build and four-arm qualification took 476 seconds on M5 and 38 seconds on Xeon. The subsequent sweeps reused those products.

| Host and seed | Sweep, seconds | Median case, ms | 95th percentile, ms | Slowest case, ms |
|---|---:|---:|---:|---:|
| M5 Max, 20261102 | 164 | 90.4 | 186.4 | 637.2 |
| M5 Max, 7112026 | 176 | 93.3 | 208.3 | 1075.9 |
| Xeon 8573C, 20261102 | 141 | 74.9 | 170.7 | 774.0 |
| Xeon 8573C, 7112026 | 142 | 75.2 | 173.2 | 786.1 |

The [measurement directory](measurements) contains all four compressed raw reports and the controlled groups. The normal CLI reads the compressed reports directly.

```sh
results=benchmarks/results/2026-11-02-history/measurements
./benchmarks/bench compare "$results/stock-xeon-20261102.json.gz" "$results/stock-xeon-7112026.json.gz" \
  --baseline before --minimum-effect 0.05 --status slower
python3 benchmarks/results/2026-11-02-history/summarize.py --out "$results"
```

## Diagnosed differences

- The checked optimizer folds a zero shift or zero-seeded XOR before the specialized map planner recognizes the loop. Restoring the guarded counted map reduced a 1,024-sample S16LE copy from 582 ns to about 15 ns on Xeon. The affected families include PCM, Netpbm swaps, extract-plane lanes and disjoint packet copies. The checked-IR probe retains rejection of wrong shifts, overwritten samples and changed control flow. The original wide 32-bit WAVE call under Clang rose from 63 to 392 ns on Xeon and from 59 to 69 ns on M5. The separate GCC runs rose from 64 to 742 ns and from 85 to 289 ns. The 24-bit case missed specialization in both compilers. [PCM experiment](diagnostics/pcm-maps.md) · [Both WAVE cohorts and IR diagnosis](evidence/optimizer/wave-layouts.md)
- Mutable ordered-map iteration has a longstanding gap against Rust. Alternating directions over 4,096 pairs used 1,088,348 guest instructions, versus 269,337 in the forward control. Both performed 4,096 takes/restores and 820 spine descents. The alternating path moved more than 4 MB through SIMD stack operations. Passing one checked direction reduced its measured time to 0.58–0.63× stock. [Ordered iterator evidence](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ordered/alternating-diagnosis.json.gz)
- Reachable checked lowering used 21.7% more CPU after unification on M5 and 18.4% more on Xeon. Checking and exporting the bounded 128-procedure module also rose on Xeon. These compiler measurements retain process CPU and peak RSS separately from native execution. A 21-export PCM replay independently reproduces the Xeon cost. Matching native C and objects across the two post-unification source forms isolates compiler work from runtime changes. [Paired compiler evidence](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/paired.json.gz) · [Export attribution](evidence/research/compiler-exports.md) · [Downstream compiler and scheduling measurements](evidence/optimizer/compiler-observers.md)
- Counting DAUD samples exposes vector loops for its unequal source and destination widths. On Xeon this reduced encoding from roughly 4,000 ns to 250 ns and decoding from 1,550 ns to 359 ns. Both compiler revisions share the original cursor shape. Signed fixed-point volume and exact S16-to-F32 conversion have separate controls. [Audio experiments](groups.json) · [Audio case evidence](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/triage/ffmpeg-audio.json.gz)
- WavPack clipping became competitive with Rust in the element-counted, signed-row experiment. Across 20 shared buffer placements the Xeon median Vive/Rust ratio was 0.996. [WavPack placement study](diagnostics/wavpack-clip.md)
- The H.264 CABAC decoders produced identical pixels and syntax observations. Post/pre was 1.0002 on both measured streams. On the 720p stream, the checked post-unification decoder took about 9% longer than stock FFmpeg. [CABAC decoder and syntax controls](../../studies/ffmpeg/cabac/README.md)
- The selected MSZH backpointer implementation took 1.013× stock decoder wall time at 32 frames and 1.003× at 256 frames. A separate marked run counted 384 callbacks and 48,688 copied bytes in the shorter stream. All three decoder products matched every output pixel. [Registered MSZH replay](../../studies/ffmpeg/mszh/README.md)
- The DefraDB fused window scanned 4,096 cloned documents at width 65 in 461 µs on Xeon, versus 549 µs for composed Vive, 430 µs for C++ and 428 µs for Rust. Across four slow queries in the rebuilt applications, fused/pristine ranged from 1.007× to 1.014×. The runs checked 602,496 row appearances and the complete responses for 12 original query cases. [Application and component measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/defradb/fifo-four-arm.json.gz)
- On the original AMV film, the selected checked resampler callback accounts for 228.2 million of the 229.1 million excess guest instructions. The stock, pre and post processes wrote the same 6,350,464 output bytes. The routine study uses eight frames and a 16,384-sample fixed-PCM control. The complete film remains available with `--full`. [FIR attribution](../../studies/ffmpeg/audio_dispatch/attribution-linux.json) · [Registered FFmpeg products](../../studies/ffmpeg/results/README.md)
- Dense word splitting on M5 took 2.42× longer after relinking despite identical kernel and clock objects. At the same linked layout, post/pre was 0.98× or 1.00×. Cached-key word sorting and UTF-8 iteration also showed placement-sensitive results. [Slice diagnostics](diagnostics/slices.md)

The authoring studies separately recount AVI and AIFF source, early codec implementations, two-stream A/V and parallel pipelines. They preserve the historical tokenizer and source revision for each comparison. [Source-accounting results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/source-accounting.json.gz)

The source investigations distinguish isolated mechanisms from whole-call measurements that still need profiling. [Baseline investigation ledgers](evidence/triage) · [Full stock results](measurements/overview.json)
