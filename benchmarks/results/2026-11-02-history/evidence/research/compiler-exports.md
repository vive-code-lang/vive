# FFmpeg compiler export costs

The two studies compare the pre-unification Core compiler at `b5df8260c` with the post-unification compiler at `c6014b6e7`. Each timed export starts a new `nativeC` process. The measurements ran on an Intel Xeon Platinum 8573C and an Apple M5 Max on November 2, 2026. The laptop measurements ran after the M5 stock timing reservation was released. The receipts retain source-host capture timestamps, compiler revisions, per-window samples and the unit of each metric. [Backpointer receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-backptr-export.json.gz) · [PCM receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-pcm-layout-exports.json.gz)

## Backpointer and adjacent windows

Two independently seeded, 16-block Xeon windows measured each fresh export and a no-argument startup control. The table gives paired post/pre wall-time ratios. The receipts retain child CPU time and peak RSS for every process.

| Command | Seed 491 | Seed 7742 | Extra guest instructions after subtracting startup |
|---|---:|---:|---:|
| No-argument startup | 1.036 | 1.009 | — |
| Export `av_backptr` | 1.083 | 1.094 | 1,918,624 |
| Export `swap_adjacent` | 1.099 | 1.119 | 2,289,180 |
| Export the edited `av_backptr` | 1.088 | 1.095 | 1,843,038 |

The post compiler spent 901,927 inclusive guest instructions in `accessBounds` on the backpointer and 1,494,361 on the swap. This pass solves bounds over the checked control-flow graph and can use cursor relationships to remove redundant checks. Stored-word analysis took 667,310/667,507 instructions before/after for the backpointer and 740,020/740,293 for the swap. Keeping only the selected procedure produced identical C within each issuer and still left 1.83 million and 2.13 million additional post instructions. The M5 intervals overlapped parity for the fresh exports. [Checked access pass](../../../../../core/Vive/Core/Optimize/Access.lean) · [Reachable lowering issue #88](https://github.com/vive-code-lang/vive/issues/88)

The original timing record retains the edit command and clocks. The replay changes the output cursor increment to recompute it from the advanced input cursor and back distance. The original and edited exports passed 44 native output, refusal and canary comparisons per host. Both Linux checkers accepted adjacent windows and rejected overlapping windows, producing a normalized 28-token `o200k_base` and 27-token `cl100k_base` diagnostic. The post checker passed on M5. The available pre M5 product covered native compilation and execution. Six published source forms and all six archived diagnostic strings reproduced their original token counts. The remaining two draft source forms have retained totals. [Original measurements and authoring evidence](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/avutil/backptr/README.md)

## PCM producer forms

Each sample exports the original 21 PCM map entries in 21 fresh processes. Two separate 12-block windows used the original rotating three-arm order. The fixed producer runs with both issuers. The named layout family runs with the post issuer.

| Comparison | Xeon A | Xeon B | M5 A | M5 B |
|---|---:|---:|---:|---:|
| Post fixed / pre fixed | 1.238 | 1.214 | 1.101 | 1.095 |
| Post family / post fixed | 0.998 | 1.001 | 1.082 | 0.992 |

Both Xeon windows resolved the post fixed-producer slowdown. On M5, one interval for each comparison included parity. All 21 post fixed and named exports produced byte-identical C and objects on both hosts. The fixed-producer C total fell from 76,167 to 66,123 bytes. The Linux object total fell from 31,832 to 29,048 bytes, while the M5 object total rose from 24,800 to 28,064 bytes. Both issuers produced 16 identical C units and 18 identical objects when switching the historical inline bit-reversal producers to their shared source.

The Linux profiles of `pcm_u8` and `pcm_16_lb` each made 26 checker-flow calls with either compiler. Their inclusive cost rose from 7.79/7.85 million to 19.85/20.01 million guest instructions. Total fresh-export cost rose from 30.48/31.53 million to 46.08/47.61 million. The two post producer forms had similar instruction counts. These application inputs give the checker-budget investigation a 21-export reproduction with matched output between the two post source forms. [Bounded-module compiler issue #89](https://github.com/vive-code-lang/vive/issues/89) · [Original layout study](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/pcm/layouts.py) · [Original bit-reversal study](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/pcm/bit_reverse.py)

## Reserved M5 repeat

The reserved M5 Max run covered both 16-block startup/exports windows and both full 12-block PCM windows. It started at 10:01:05.238 UTC and ended at 10:02:53.210 UTC on November 2, 2026. The first PCM catalog lookup exited before measurement while a separate study was being registered. The two measured PCM windows used the documented direct study command and ran serially from 10:02:18 UTC.

Backpointer, swap and edited export post/pre wall ratios were 0.991/0.996, 0.989/0.955 and 1.003/1.004. PCM post fixed/pre fixed was 1.097 [1.043, 1.166] and 1.069 [0.908, 1.145]. Family/post fixed was 0.999 [0.858, 1.028] and 1.030 [0.947, 1.070]. The reserved windows did not reproduce the consistent Xeon slowdown on M5. [Reserved M5 receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-compiler-exports-m5-reserved.json.gz)

## Reproduce

```sh
./benchmarks/bench study core-backptr-export --before-core "$BEFORE/core" --core "$AFTER/core" --samples 12 --artifacts /tmp/backptr
./benchmarks/bench study core-pcm-layout-exports --before-core "$BEFORE/core" --core "$AFTER/core" --samples 12 --artifacts /tmp/pcm
valgrind --tool=callgrind --callgrind-out-file=/tmp/swap.cg "$AFTER/core/.lake/build/bin/nativeC" export /tmp/backptr/after/controls.vive swap_adjacent vive_probe > /tmp/swap.c
callgrind_annotate --inclusive=yes --auto=no /tmp/swap.cg
```

The default paired backpointer study took 1.2 seconds on Xeon. PCM check-only runs three maps and one bit-reversal export from each producer, and took 2.24 seconds on Xeon and 3.30 seconds on M5. The three-block full PCM command took 9.18 and 11.44 seconds, respectively.
