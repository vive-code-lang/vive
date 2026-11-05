# WavPack hybrid clipping

The registered FFmpeg workload reads and writes 256 little-endian 32-bit samples. On the Xeon Platinum 8573C, Clang 18.1.3 could not determine the trip count of the generated loop that advances a byte offset by four. The code had already checked that the length was divisible by four. Counting samples up to `byte_length >> 2` and using `sample << 2` as the byte offset made that fact available to the vectorizer. [Core workload](../../../cases/ports/ffmpeg/audio/audio_wv_clip/stream.vive) · [Counted C patch](../variants/audio_wv_clip/counted-signed.patch)

| Implementation | Rotation A, ns/block | Rotation B, ns/block |
| --- | ---: | ---: |
| Pre-unification Vive | 262.68 | 262.20 |
| Post-unification Vive | 262.21 | 262.13 |
| Count samples in stock C | 262.49 | 262.21 |
| Hoist access checks and narrow signed comparisons | 162.73 | 162.14 |
| Change the latter loop to an equality exit | 162.82 | 162.75 |
| Count samples and hoist access checks | 72.79 | 72.76 |
| Count samples, hoist checks and narrow signed comparisons | 20.66 | 20.62 |
| Add disjoint pointer qualifiers to the latter | 20.38 | 20.32 |
| Clang++ | 58.63 | 58.61 |
| Rust 1.88 | 15.48 | 15.44 |

The counted, hoisted, signed C and Rust loops both process 32 samples per iteration with four 256-bit loads, signed compares and masked minima, variable shifts, and four stores. The captured samples were all in range. The qualification separately exercised signed saturation, shifted limits and short buffers. Every arm produced the complete 1,024-byte FFmpeg output with CRC32 `2ecea97c`.

The original driver allocates its buffers separately for each library. A traced replay placed the counted C input and output at offsets 24 and 16 modulo 64, and Rust's at 8 and 0. At identical addresses the median counted C/Rust ratio across 20 placements was **0.996**, with placement medians ranging from 0.977 to 1.038. The modulo-64 offsets alone explain part of the per-process difference. The shared-buffer replay also fixes the distance between the buffers and runs every library in one process. The receipt includes all 104 balanced-block checksums and 1,000 same-address observations. [Raw measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/wavpack-clip-samples.json.gz)

## Replay

Set `built` to the stock four-arm build directory containing `build.json`, `out` to a scratch directory and `cpu` to an available Linux CPU. Both runners use that build's compiler flags, runtime and fixtures.

```sh
history=benchmarks/results/2026-11-02-history
python3 "$history/replay.py" wavpack-clip-count --built "$built" \
  --out "$out/count" --cpu "$cpu" --cycles 2 --sample-ms 2 --seed 38839 --seed 49351
python3 "$history/diagnostics/wavpack_clip_placement.py" --built "$built" \
  --out "$out/placement" --cpu "$cpu"
```

Use `--check-only` on the group or `--quick` on the placement replay to check the fixture. The group adds the standard same-code control. The placement replay uses the stock `bench::measure` loop, checks both refusal paths and all eight guard bytes, and computes the expected checksum from the golden PCM including warm-ups. Its extra `admitted` control assumes valid, disjoint spans to measure the cost of the export's entry checks. The full replay writes per-arm samples to `placement.tsv` and paired medians to `placement.json`.
