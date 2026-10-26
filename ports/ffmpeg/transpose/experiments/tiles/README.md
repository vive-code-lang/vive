# Checked transpose tiles and byte windows

The [selected Vive implementation](../../transpose.vive) borrows one 12-byte output window for an RGB24 quartet and one 32-byte output window for four RGBA word stores. The registered RGB output-window implementation took **0.785–0.808× the time of the same implementation without that window** across the four RGB24 cases. Adding only an input window took 1.113–1.145× the time without a window. The selected worker has 4,308 bytes of arm64 text in a 5,272-byte object. The same 4,308 linked instruction bytes appear in the released FFmpeg executable and the measured graph. [Independent qualification and footprint](macos-arm64/qualification.json)

At 1280×720 RGB24, the selected graph took 0.929× stock time clockwise and 1.062× counterclockwise. For RGBA at the same resolution, the counterclockwise ratio ranged from 1.206× to 1.459× with different input pitches. These measurements cover a warm, single-threaded registered AVFilter graph on one M5 Max.

## Input versus output windows

The maintained experiment crosses two checked source changes, borrowing an input window around twelve RGB bytes and borrowing an output window around twelve RGB bytes. Plain enables neither, read enables only input, write enables only output, and both enables both. All four retain the same 4×4 RGB tile organization and the checked 32-byte destination window for RGBA. The table gives medians and inclusive interquartile ranges of within-block elapsed ratios, with 12 matched blocks per cell.

| RGB24 input | Rotation | Read / plain | Write / plain | Both / write | Both / read |
|---|---|---:|---:|---:|---:|
| 321×183 | CW | 1.119 (1.105–1.223) | 0.801 (0.772–0.868) | 1.004 (0.923–1.037) | 0.721 (0.685–0.726) |
| 321×183 | CCW | 1.122 (1.046–1.169) | 0.785 (0.739–0.850) | 1.059 (0.945–1.122) | 0.734 (0.706–0.790) |
| 1280×720 | CW | 1.113 (0.945–1.167) | 0.792 (0.734–0.805) | 1.048 (0.968–1.210) | 0.780 (0.723–0.858) |
| 1280×720 | CCW | 1.145 (1.100–1.247) | 0.808 (0.763–0.853) | 0.981 (0.887–1.085) | 0.738 (0.589–0.805) |

Both/write compares adding the input window once the output window is already present. Those four interquartile ranges all include 1. The selected write-only version retains the output-window improvement with fewer input-view operations.

## RGBA tile shape and source pitch

The residual family started from the previously qualified packed algorithm. Compact simplified the source and retained the packed tiles. Macro visited the same 4×4 leaves in 8×8 groups. Strip introduced a 2×8 RGBA grouping. Window retained those groups and used one checked 32-byte destination span for four writes.

For 1280×720 RGBA, FFmpeg allocated the input at visible width, width + 16 or width + 32, then the driver restored the visible width. The input linesizes were 5,120, 5,184 and 5,248 bytes, while output linesize stayed 2,880. Every visible output byte matched unpadded stock at the same geometry and rotation. The table shows the quieter repeat and the selected maintained worker from its separate cohort. The runs recorded elapsed time and frame pitches. They collected no hardware cache counters.

| Input pitch (bytes) | Rotation | Window / strip | Window / stock | Selected write / stock |
|---:|---|---:|---:|---:|
| 5,120 | CW | 0.795 (0.755–0.870) | 0.971 (0.960–1.135) | 0.955 (0.903–0.994) |
| 5,120 | CCW | 0.746 (0.705–0.860) | 1.115 (1.090–1.260) | 1.206 (1.086–1.387) |
| 5,184 | CW | 0.803 (0.714–0.871) | 1.125 (1.081–1.192) | 1.260 (1.095–1.413) |
| 5,184 | CCW | 0.746 (0.707–0.809) | 1.451 (1.397–1.572) | 1.459 (1.301–1.697) |
| 5,248 | CW | 0.772 (0.717–0.893) | 1.033 (0.952–1.153) | 1.074 (0.984–1.162) |
| 5,248 | CCW | 0.859 (0.697–1.001) | 1.263 (1.195–1.499) | 1.264 (1.187–1.368) |

## Registered filter results

The time columns give median milliseconds per frame. The ratios use within-block measurements, so they can differ from the ratio of the displayed medians. The [per-arm table](macos-arm64/cells.tsv) gives absolute medians, inclusive IQRs and stock-relative intervals for all 288 case/arm/cohort combinations. Each original results JSON also has all 15 pairwise contrasts per cell.

| Format | Input | Rotation | Input pitch | Stock ms | Vive ms | Vive / stock (IQR) |
|---|---|---|---:|---:|---:|---:|
| RGB24 | 321×183 | CW | 1,152 | 0.0292 | 0.0178 | 0.594 (0.573–0.618) |
| RGB24 | 321×183 | CCW | 1,152 | 0.0293 | 0.0182 | 0.617 (0.609–0.709) |
| RGB24 | 1280×720 | CW | 3,840 | 0.3588 | 0.3508 | 0.929 (0.908–0.991) |
| RGB24 | 1280×720 | CCW | 3,840 | 0.3623 | 0.4161 | 1.062 (0.978–1.109) |
| RGBA | 321×183 | CW | 1,344 | 0.0219 | 0.0111 | 0.530 (0.481–0.556) |
| RGBA | 321×183 | CCW | 1,344 | 0.0209 | 0.0119 | 0.565 (0.521–0.589) |
| RGBA | 1280×720 | CW | 5,120 | 0.3003 | 0.2922 | 0.955 (0.903–0.994) |
| RGBA | 1280×720 | CCW | 5,120 | 0.2899 | 0.3664 | 1.206 (1.086–1.387) |
| YUV420P | 321×183 | CW | 384 | 0.0211 | 0.0101 | 0.482 (0.468–0.500) |
| YUV420P | 321×183 | CCW | 384 | 0.0226 | 0.0108 | 0.478 (0.463–0.500) |
| YUV420P | 1280×720 | CW | 1,280 | 0.2873 | 0.1741 | 0.596 (0.576–0.621) |
| YUV420P | 1280×720 | CCW | 1,280 | 0.2854 | 0.1815 | 0.643 (0.617–0.706) |
| RGBA | 1280×720 | CW | 5,184 | 0.2525 | 0.2926 | 1.260 (1.095–1.413) |
| RGBA | 1280×720 | CCW | 5,184 | 0.2820 | 0.3928 | 1.459 (1.301–1.697) |
| RGBA | 1280×720 | CW | 5,248 | 0.2389 | 0.2511 | 1.074 (0.984–1.162) |
| RGBA | 1280×720 | CCW | 5,248 | 0.2605 | 0.3404 | 1.264 (1.187–1.368) |

## Recorded runs

Each run used six arms, 16 cells and 12 blocks per cell, producing 1,152 ordered observations. Two six-block Williams designs balanced all six positions and all ordered adjacent arm pairs within each cell. A process checked two distinct inputs before the timed interval, processed about four million source pixels, and checked two frames afterward. Timing includes buffer reference, registered filter dispatch, output allocation and release. The source frames and graph stay resident. The [small benchmark driver change](patches/bench-stride.patch) adds the pitch control and reports observed input and output linesizes.

All three runs used Apple Clang 21.0.0, macOS 26.7.1 and a shared 18-core Apple M5 Max without hardware affinity. Each AVFilter graph requested one thread.

| Capture | Interval on 2026-10-26, UTC | One-minute load, before → after | Records |
|---|---|---|---|
| Residual, concurrent CPU job | 21:51:38.210654–21:52:00.668198 | 13.91 → 11.20 | [Samples](macos-arm64/residual-overlap/samples.tsv) · [Results](macos-arm64/residual-overlap/results.json) · [Admission](macos-arm64/residual-overlap/admission.json) · [Build](macos-arm64/residual-overlap/provenance.json) |
| Residual, same executable files | 21:59:51.305278–22:00:14.078131 | 13.76 → 12.58 | [Samples](macos-arm64/residual-quiet/samples.tsv) · [Results](macos-arm64/residual-quiet/results.json) · [Admission](macos-arm64/residual-quiet/admission.json) · [Build](macos-arm64/residual-quiet/provenance.json) |
| Maintained, input and output windows | 22:00:15.723877–22:00:36.666225 | 12.37 → 12.08 | [Samples](macos-arm64/maintained/samples.tsv) · [Results](macos-arm64/maintained/results.json) · [Admission](macos-arm64/maintained/admission.json) · [Build](macos-arm64/maintained/provenance.json) |

An external direct-vector runner recorded 36 child lifetimes spanning 22.449410 of the first run’s 22.457544 seconds. The last of its 576 children exited at 21:54:54.948048 UTC. None overlapped either later run. These wall intervals establish overlap. They do not identify placement on particular cores or the size of a timing effect in an individual cell. Every original observation is retained. The repeat used the same executable files, inputs, order and seed. [External process intervals](macos-arm64/coexistence.json)

## Sources and replay

The registered adapter and benchmark driver are pinned at `536fbd2974fa9a665ce9719927873809a018ca87», Core/nativeC and runtime at `fc5d5d5307b5efda65744ae73528238c06740a34», and FFmpeg n8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1». The [prior packed source](../dispatch/packed.vive) and its four-arm results were published at `7caa2bb5b22d988091ae6a1234f7f43556baf35a».

The residual family starts from [compact.vive](compact.vive). The replay applies the macro, strip and window patches in order. The maintained family starts from the [selected production source](../../transpose.vive) at `1162154bc891b13998faf14e6df19abe87513bf7». From write, the replay removes the RGB output window to reconstruct plain, then adds the input window to reconstruct read. The both patch adds an input window directly to write. Each patch reproduces the measured source byte for byte. The replay rebuilt each complete generated C file and native object identically and passed all 16 registered input/output oracles on macOS. Full FFmpeg replay on Linux remains untested.

Prepare the original matched FFmpeg stock and optional checked-filter trees using the [baseline build instructions](https://github.com/vive-code-lang/vive/blob/536fbd2974fa9a665ce9719927873809a018ca87/ports/ffmpeg/transpose/README.md). All nonstock clients link the same registered adapter and FFmpeg static libraries. Each variant supplies one symbol, `vive_transpose_slice». The recorded linker map identifies its provider. Both source families use the prequalified stock build as their control.

```sh
runner=ports/ffmpeg/transpose/experiments/tiles/compare.py
python3 "$runner" --family residual --stock "$STOCK_BUILD" \
  --candidate "$CANDIDATE_BUILD" --native-c "$NATIVE_C" --runtime "$CORE_RUNTIME" \
  --out "$FRESH_RESIDUAL"
python3 "$runner" --family maintained --stock "$STOCK_BUILD" \
  --candidate "$CANDIDATE_BUILD" --native-c "$NATIVE_C" --runtime "$CORE_RUNTIME" \
  --out "$FRESH_MAINTAINED"
```

These commands perform admission only. For a separate timing, use `--measure» with the same admitted directory. To repeat on the original executable files, pass `--admitted-from "$FRESH_RESIDUAL"», `--measure» and a new `--out» path.

Ordinary and ASan/UBSan checks independently ran 18,816 direct cases and 15 atomic refusals per source, four accepted and eight rejected frame views, three injected worker failures and a 323-byte output perturbation. The registered graph and CLI covered 76 stock-paired cases, 32 candidate-only wide-format cases and four negotiation refusals. Each source passed the two original upstream FATE targets (50 frame and 156 pixel-format records). Upstream FFmpeg archives used ordinary release objects throughout. Sanitizers covered the checked exports, guards, adapter and fault controls. [QA and relocated instructions](macos-arm64/qualification.json)
