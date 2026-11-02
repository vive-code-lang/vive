# Registered H.264 intra prediction

These studies run the five measured versions of the Vive predictor inside FFmpeg's H.264 decoder. The original C client preloads the packets, warms the decoder with one playback, then times complete decodes on the same AVCodec context. The measured interval includes decoder flush, packet submission, frame receive and frame release. Input reads, process startup, the warm playback and pixel comparisons occur outside the interval.

| Study suffix | Checked callbacks | Default stream | Full timed streams |
| --- | ---: | --- | ---: |
| `luma16` | 7 | 16-frame intra16-8 | 5 |
| `spatial` | 19 | 16-frame intra16-8 | 5 |
| `chroma` | 30 | 20-frame YUV 4:2:2 | 7 |
| `filtered` | 42 | 48-frame High profile | 7 |
| `lossless` | 52 | 8-frame lossless 4:2:2 | 7 |

```sh
./benchmarks/bench study ffmpeg-h264-intra-filtered
./benchmarks/bench study ffmpeg-h264-intra-filtered -- --comparison unification --case high
./benchmarks/bench study ffmpeg-h264-intra-filtered -- --comparison portable --case high
./benchmarks/bench study ffmpeg-h264-intra-filtered -- --comparison instructions --case high --artifacts /tmp/h264-pred-ir
./benchmarks/bench study ffmpeg-h264-intra-chroma -- --comparison specialize --case intra16-8
./benchmarks/bench study ffmpeg-h264-intra-lossless -- --full --all-streams --output /tmp/h264-pred.json
```

The first run builds FFmpeg 8.1.1 and the pinned Core compiler. It needs Clang, Make, Git, Lean/Lake 4.19 and the assembler used by the host FFmpeg build. Set `--cache DIR` to share prepared products. An existing matching FFmpeg SDK can be supplied with `--stock-sdk DIR`, and `--issuer historical=PATH` can supply an already built nativeC. The pre/post study also accepts `--issuer before=PATH` and `--issuer after=PATH`. On Linux, `--cpu N` pins the decoder and its measurement driver.

The default clocks one complete playback per arm in every possible arm order. The first two stages compare stock and checked. The other three also run the preceding checked stage. `--full` restores the original twelve rounds and twelve measured playbacks per child. `--all-streams` extends correctness checks to the original 14, 18 or 20 streams for the selected stage. `--history-only` regrades the original case order, frame denominator, FPS, median ratios and inclusive quartiles directly from the five published timing tapes.

The historical products use Core `9791ff06` and the original host-specific runtime headers. The unification comparison issues the same port source with `b5df8260` and `c6014b6e`. Each registered build replaces the predictor translation unit and its checked provider while keeping the other stock FFmpeg objects fixed. The first seven callbacks predate their independent Git snapshot. Their retained source patch reconstructs the actual five port and integration inputs from the published 19-callback source.

The portable comparison installs FFmpeg's own C function in each slot that the selected Vive port overrides. Other H.264 functions retain their normal CPU dispatch. The study reads all nine function tables for five bit depths and three chroma formats and resolves their actual linked symbols. The instruction comparison uses Valgrind's second `decode_clip` dump, which is the single measured playback after the warm playback. It resolves the guest's tables independently. Some handwritten assembly entries have incomplete function attribution under Callgrind. The complete decoder instruction count and the matched C-to-checked call counts remain available.

The specialization comparison compiles the post-unification checked exports and FFmpeg registration into LLVM bitcode. Both checked arms carry the same inline annotations, checks and runtime headers. The split arm optimizes each module independently. The specialized arm links the modules before optimization so Clang sees the mode and depth supplied by each registered wrapper. Stock supplies the third arm. Set `--llvm-link PATH` when the matching LLVM linker is outside the command path.

Each run compares all decoded pixels to stock. Instrumented checked builds also reproduce the ordered depth, shape and mode events. A predecessor can be checked on a later stream by projecting the later tape onto the predecessor's distinct operation tags. `--artifacts DIR` retains the complete pixel reference, event streams and any requested Callgrind profiles. The independent Clang++ and Rust comparisons for the ten constituent predictor kernels are linked from the H.264 intra-prediction entry in the native video catalog.
