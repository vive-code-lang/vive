# Fixed byte fields on WAV, PNG and MD5

With good, truncated and malformed WAV frames mixed, the Clang-built parser used 15–26% less time and the GCC-built parser used 13–14% less time across three matched function addresses. Full PNG headers still cost more than the Rust and C++ controls. Clang sped up full MD5 initialization at all three addresses, but both controls were faster there too.

The measurements use ordinary Vive procedures from the FFmpeg port and the standard library, unchanged between the two compilers. The baseline is `e12e385` and the candidate is `6ca5741`. The host supplies a byte buffer and space for output words. Each implementation checks the same address extents, output disjointness and format semantics. A failed call leaves the output sentinel in place. MD5 writes an 88-byte state only when the full state fits. [WAV source](https://github.com/vive-code-lang/vive/blob/6ca5741a530398ca8a9eb0b1668fdb07a8c63f29/ports/ffmpeg/wav_stream.vive) · [PNG source](https://github.com/vive-code-lang/vive/blob/6ca5741a530398ca8a9eb0b1668fdb07a8c63f29/ports/ffmpeg/png_file.vive) · [MD5 source](../../../std/md5.vive) · [C++ control](timing/controls.cpp) · [Rust control](timing/controls.rs)

## Elapsed time

Each entry below is nanoseconds per complete call for a valid input. It is the median of the three per-address medians, rounded to two decimals. The Rust object is built with rustc 1.88 in both profiles. Clang 18 or GCC 13 builds Vive’s generated C and the harness, with the corresponding C++ compiler for the C++ arm. Placement, toolchain and failure input all matter. [All 66 per-placement cells](results/cells.tsv)

| Toolchain | Export | Parent Vive | New Vive | Rust | C++ |
| --- | --- | ---: | ---: | ---: | ---: |
| Clang | WAV stream header | 3.12 | 2.98 | 3.55 | 3.23 |
| Clang | PNG IHDR | 25.26 | 25.47 | 19.54 | 21.07 |
| Clang | MD5 init | 6.45 | 5.81 | 4.19 | 3.73 |
| GCC | WAV stream header | 3.76 | 3.29 | 3.53 | 2.91 |
| GCC | PNG IHDR | 28.56 | 28.36 | 21.61 | 22.45 |
| GCC | MD5 init | 4.00 | 4.01 | 4.32 | 3.81 |

- **WAV.** At entry residues 0, 16 and 32 modulo 64, the paired new/parent medians on mixed inputs were 0.850, 0.739 and 0.772 with Clang, and 0.871, 0.857 and 0.870 with GCC. Truncated WAV improved at all six placements. The full Clang frame at residue 16 was 1.020 with an interquartile range of 0.985–1.088. The GCC bad-tag path regressed to 1.142 at residue 0, improved to 0.922 at residue 16 and measured 1.049 at residue 32.
- **PNG.** GCC’s truncated-header ratios were 0.850, 0.851 and 0.856. Bad-header ratios were 0.818, 0.809 and 0.794. For valid PNGs, the paired interquartile range included 1 at every placement in both toolchains. With Clang, the truncated case at residue 16 rose to 1.041 with an interquartile range of 1.019–1.088.
- **MD5.** Full-state initialization with Clang measured 0.934, 0.921 and 0.894 of the parent. Short-context ratios were 1.084, 0.906 and 1.019. With GCC, all nine interquartile ranges for full, mixed and short contexts included 1. In the Clang candidate the 64-byte clear still calls `memset` with a dynamically clamped length, whereas the matched controls have a constant-length initialization.

The public WAV function shrank from 147 to 114 bytes with Clang and from 171 to 157 bytes with GCC. Clang’s public MD5 initialization shrank from 182 to 135 bytes. PNG’s Clang entry stayed at 169 bytes and calls a private worker. The layout tables include both the public symbol and the combined text of its translation unit. [Clang layouts](results/clang-layout.tsv) · [GCC layouts](results/gcc-layout.tsv)

## Compiler cost

The geometric mean of the 480 paired export and program compile-time ratios was **1.0185**. The median of the 20 case medians was 1.0179. Twelve case interquartile ranges lay wholly above 1, including WAV, MD5 init/update and PNG. The other eight included 1. The observations include starting the native compiler CLI, loading and checking the input, and emitting C. They do not identify which stage accounts for the difference. [Compiler observations](results/compile.tsv) · [Per-case summary](results/compile-cells.tsv)

## What was timed

Each C toolchain ran 48 blocks for each of 11 export/input shapes at each of three entry placements on f89 Linux x86-64 logical CPU 68. All 24 permutations of the four arms ran twice in each cell. The linker placed each public entry at exactly residue 0, 16 or 32 modulo 64. Every arm saw the same 256 prepared buffers, start offsets 0–3, caller output convention and call order. WAV mixes finite and open RIFF sizes. PNG computes and checks the IHDR CRC. MD5 reuses writable contexts. The timer covers 131,072 calls per process, initializing output sentinels and folding results into a digest. Fixture construction, process launch and the one-time byte-for-byte oracle checks are outside that interval. Both the per-call oracle on the input bank and the independent expected digest must pass. The 12,672 native observations form 3,168 complete four-arm blocks. Interquartile ranges describe the dispersion of paired block ratios on this one host. [Clock and workload](timing/clock.c) · [Clang observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/optimizer/literal-bytes/results/clang-timings.tsv) · [GCC observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/optimizer/literal-bytes/results/gcc-timings.tsv) · [Measurement driver](timing/measure.py)

The reference and native checks also cover failed reads with caller-visible old words, stores before a later refusal, distinct recovery targets, unrepresentable endpoints, and private calls through projected byte windows. The independent DefraDB varint/window fixture matched 84 native and 84 reference outcomes per compiler, including its original Rust oracle. Its three generated C exports were unchanged. These measurements cover leaf calls and compiler invocations. Codec throughput and end-to-end database queries have different lifecycles. [Correctness drivers](README.md)

## Reproduce

Build `core/` at both revisions with the pinned Lean toolchain and place the checked-out candidate benchmark files in the current directory. Set `OLD_CORE` and `NEW_CORE` to those absolute Core paths. Use an available logical CPU, and use separate output directories for the two C toolchains.

```sh
python3 timing/measure.py --parent-core "$OLD_CORE" --candidate-core "$NEW_CORE" \
  --parent-revision e12e3856bbe841b2afd066dc6dae03f3e2444bdd \
  --candidate-revision 6ca5741a530398ca8a9eb0b1668fdb07a8c63f29 \
  --port-revision 6ca5741a530398ca8a9eb0b1668fdb07a8c63f29 \
  --ports "$NEW_CORE/../ports/ffmpeg" --cc clang --cxx clang++ --rustc rustc \
  --cpu "$CPU" --cycles 2 --out "$OUT/clang"
```

For the GCC cohort use `--cc gcc --cxx g++ --out "$OUT/gcc"`. The compiler study used the following six exports in addition to the driver’s default requests.

```sh
MEDIA="$NEW_CORE/../ports/ffmpeg"
PATH_FIXTURE="$NEW_CORE/bench/optimizer/literal-bytes/paths.vive"
python3 "$NEW_CORE/bench/optimizer/value-ranges/measure_compile.py" \
  --parent "$OLD_CORE/.lake/build/bin/nativeC" --candidate "$NEW_CORE/.lake/build/bin/nativeC" \
  --ports "$NEW_CORE/../ports/defradb" --cpu "$CPU" --out "$OUT/compile.tsv" \
  --export wav_stream "$MEDIA/wav_stream.vive" wav_stream_start \
  --export png_header "$MEDIA/png_file.vive" png_file_header \
  --export md5_init "$NEW_CORE/std/md5.vive" md5_init \
  --export md5_update "$NEW_CORE/std/md5.vive" md5_update \
  --export nested "$PATH_FIXTURE" projected_header --export formal_effect "$PATH_FIXTURE" observe_word
```
