# PCM conversion and signed gain rows

Four generated-C controls recover most or all of the stock throughput on the registered PCM24, 64-bit PCM, MP3 normalization and Q8 gain fixtures. These gaps occurred in both checked compilers. The separate 16/32-bit PCM regression arose when constant folding prevented selection of the counted map. [Captured PCM map regression](pcm-maps.md)

The table gives median nanoseconds per complete packet or plane from two independent seeds on an Intel Xeon Platinum 8573C. The checked pre/post, Clang 18.1.3 C++ and Rust 1.88.0 arms ran alongside the literal saved variants on CPU 80. Each arm checked the full output and refused publication before timing. [All paired blocks and broad correctness receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/audio-row-samples.json.gz)

| Case | Post, two seeds | Checked control, two seeds | Stock C++ / Rust, first seed |
| --- | ---: | ---: | ---: |
| PCM24 decode, 160 samples | 100.7 / 101.0 | 16.65 / 16.73 | 17.80 / 45.90 |
| PCM24 decode, 4,096 samples | 2,298 / 2,291 | 384.5 / 384.4 | 388.0 / 1,141 |
| PCM24 encode, 160 samples | 102.2 / 101.8 | 31.79 / 31.79 | 161.5 / 28.66 |
| PCM24 encode, 4,096 samples | 2,292 / 2,297 | 854.3 / 854.3 | 4,073 / 816.8 |
| S64 endian conversion, 1,024 samples | 301.6 / 302.0 | 120.2 / 120.2 | 119.7 / 134.0 |
| MP3 S16 to F32, 1,152 samples | 792.9 / 801.1 | 67.6 / 79.9 | 66.8 / 69.1 |
| Q8 gain 384, 4,096 samples | 2,934 / 2,936 | 938.1 / 933.7 | 1,410 / 711.4 |
| Q8 gain 65,536, 4,096 samples | 2,956 / 2,949 | 922.6 / 935.8 | 1,421 / 693.5 |

**Packed PCM24.** Counting input elements retains the original noncapturing 24-to-32 or 32-to-24-bit mapper, capacity checks and fallback. It enables the decoder to reach Clang C++ throughput. The 160-sample encoder still takes 1.091× Rust at identical addresses. This is the same outer-loop opportunity seen in the noncapturing DAUD maps. [PCM24 procedures](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/pcm24.vive) · [Counted patch](../variants/audio_convert/counted.patch)

**Full-width captured PCM.** `ByteMap.storeElement` omits an output-range check for a full 64-bit lane because every word fits. `CountedMap.callAt?` expects that check, so the 64-bit case had no counted loop under either compiler. Post-unification lowering also needs the folded-body recognition used for the 16/32-bit maps. The control retains the original XOR mapper, arbitrary 64-bit capture, checked source and destination extents, and unaligned byte transport. Each of the pre, post and counted bodies passed 294 arbitrary-capture histories and 819 short, partial or overlapping-view refusals. [Map expansion](../../../../core/Vive/Core/ByteMap.lean) · [Planner](https://github.com/vive-code-lang/vive/blob/c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd/core/Vive/Core/Optimize/CountedMap.lean) · [Counted patch](../variants/audio_pcm_endian/word-row.patch)

**MP3 signed normalization.** Removing the per-sample byte checks alone is flat. Converting the input directly from signed S16 inside the constrained IEEE worker reduces the packet from about 793 to 329 ns. Every S16 value and its product with 2⁻¹⁵ are exactly representable in binary32. Emitting that bounded row outside the constrained worker, after the existing environment and extent checks, lets Clang vectorize eight lanes with four interleaved groups. The checked variants matched all 65,536 input values at four preset MXCSR flag states and retained refusals for short views, an oversized count and a disallowed rounding mode. [Source](../../../cases/ports/ffmpeg/audio/audio_mp3_fixed/pcm.vive) · [Exact row](../variants/audio_mp3_fixed/exact-pre-pragma.patch)

**Signed Q8 volume.** The checked map must narrow the shifted product to signed 32 bits before clipping to S16. A counted loop alone leaves the wide-gain cost almost unchanged. The signed row with matched byte accesses takes about 1.39 µs, in the stock C++ range. Matched unaligned 16-bit loads and stores reduce it to 0.92–0.94 µs. The mixed word-load and byte-store control fails Clang's memory-dependence analysis. The same checked word row compiled with `-mprefer-vector-width=512` takes 0.70–0.71 µs, in the Rust range on this Xeon. That flag leaves the original checked body at about 2.95 µs. The fresh 8,192-byte plane reset is included in every stock and controlled timed call. All 65,536 S16 values matched at nine gains, including the 65,536 dispatch threshold and a large gain that wraps before clipping. [Source](https://github.com/vive-code-lang/vive/blob/4d6d3a51776bf1dd6ceb1562a39873acda751c71/ports/ffmpeg/volume.vive) · [Word-access row](../variants/audio_volume/word-word.patch)

Independent processes can put their input and output planes at different offsets within cache lines. Replaying the exact checked workload inputs through all four implementations at 30 identical source/destination placements gave median checked-control/C++ and checked-control/Rust ratios of 1.006/1.005 for S64, 0.980/1.037 for MP3 normalization and 0.198/1.091 for 160-sample PCM24 encode. The receiver validated full outputs, adjacent guard bytes and refusal state at each placement and used eight rotating arm orders of 8,192 calls. [Placement receiver](audio_row_placement.cpp) · [Replay driver](audio_row_placement.py) · [Placement samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/audio-row-placement.json.gz)

Run the normal four-arm controls on an existing native build. Adding `--check-only` runs the registered output and refusal histories without timing.

```sh
history=benchmarks/results/2026-11-02-history
python3 "$history/replay.py" pcm24-counted pcm64-counted mp3-exact-s16 volume-signed-row \
  --built "$built" --out "$out" --cpu "$cpu" --cycles 2 --sample-ms 2 --seed 718901 --seed 867331
python3 "$history/diagnostics/audio_row_placement.py" --built "$built" --out "$out/placement" --cpu "$cpu"
```
