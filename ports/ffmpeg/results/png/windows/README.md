# PNG decoding with checked byte windows

The existing PNG row engine accepts two views. In the original standalone renderer, each Adam7 row was copied into a full-width residual buffer, then the engine scanned the full row. The checked byte-window source calls the same engine with `filtered[pos,n]` and `row[0,n]`. It removes one row of scratch capacity from the original single allocation and leaves the entire 451-line PNG filter module unchanged.

The integrated renderer at `3859745` was also rebuilt from its Git archive with its own Core compiler. The ordinary standalone command and the full ASan/UBSan CLI replayed 38 generated pixel grids, 42 malformed streams, four policy refusals, six unsupported profiles and 39 FATE files. [Ordinary replay](macos-arm64.json) · [Sanitized replay](macos-arm64-sanitized.json)

At 512×384 RGBA, 720 Adam7 rows have 786,432 active bytes. The original engine scanned 1,474,560 bytes. Both ordinary and Adam7 eliminate a 786,432-byte residual copy. A checked alternative passes numeric offsets and counts through five PNG helper bodies. It achieves similar whole-command times, but it gives the callee access to the whole underlying buffer. Another control limits the iteration count while retaining the original copy.

| Full command, release Clang 18 | Window / original [IQR] | Window / numeric offset [IQR] |
| --- | ---: | ---: |
| 31×17 ordinary RGB | .997 [.941, 1.093] | 1.023 [.949, 1.085] |
| 352×288 ordinary FATE PNG | .988 [.949, 1.013] | 1.010 [.984, 1.055] |
| 641×359 Adam7 RGBA | .897 [.850, .932] | 1.010 [.979, 1.038] |
| 1024×768 ordinary RGBA | .958 [.895, 1.052] | 1.006 [.949, 1.051] |
| 512×384 Adam7 RGB | .856 [.808, .872] | .994 [.967, 1.032] |

Each row reports the median of within-block elapsed-time ratios. Lower is faster. The whole-command Adam7 reduction measured 10–14%. The ordinary-file and whole-command numeric-offset comparisons span one. Every executable passed the same 38 positive RGBA/pipe cases, 42 malformed files, four file-profile refusals, six unsupported profiles and 39 FATE images. The published release and the same source recompiled with the new Core produced byte-identical renderer C, native object and complete executable.

| Checked source | PNG + raster lines | o200k / cl100k tokens | Renderer C, bytes |
| --- | ---: | ---: | ---: |
| Published full-width renderer | 638 | 4,899 / 4,843 | 30,556 |
| Checked numeric offset | 655 | 5,059 / 5,003 | 30,173 |
| Checked call windows | 607 | 4,661 / 4,608 | 27,792 |

Token counts sum the separately encoded contents of `png.vive` and `png_file_raster.vive` using tiktoken 0.13.0. The C counts use the same public renderer symbol for each export.

## Reproduce the comparison

Use four local source snapshots. `BASE` holds the application at `dee9f233215f6cc3dc9108aa9e685c7271cca4aa`. `LIMIT` and `OFFSET` begin at that same source and apply only the corresponding control patch from this directory. `WINDOW` starts from the same application, with the updated `png_file_raster.vive`, `png_file.c` and `png_file.h` from the integrated window source. Keep the pinned input generator and oracle from `2836bc7`, including `ports/ffmpeg/png_file_check.py`, in `FIXTURES`. The source generator from `dee9f23` is unchanged there. The timed compiler was built with Lean 4.19.0 from `00f48187369501d57ea0c317481838543e50bdc7` plus the checked window feature. `nativeC` in the commands below is its executable.

Build the unchanged application twice with its ordinary `ports/ffmpeg/build.py`, once with the original compiler and once with the window compiler. Build `OFFSET` and `WINDOW` with the window compiler. Use Clang 18.1.3 throughout. All three renderer variants in the recorded cohort used the same original external codec objects and object/link order. `FFMPEG` is the pinned FFmpeg 8.1.1 executable from commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`; `FATE` is its `tests/data/images` directory.

```sh
python3 "$BASE/ports/ffmpeg/build.py" --native-c "$ORIGINAL_NATIVE_C" --cc clang-18 --out "$PUBLISHED_BUILD"
python3 "$BASE/ports/ffmpeg/build.py" --native-c "$NATIVE_C" --cc clang-18 --out "$CURRENT_BUILD"
python3 "$OFFSET/ports/ffmpeg/build.py" --native-c "$NATIVE_C" --cc clang-18 --out "$OFFSET_BUILD"
python3 "$WINDOW/ports/ffmpeg/build.py" --native-c "$NATIVE_C" --cc clang-18 --out "$WINDOW_BUILD"

taskset -c 42 python3 "$EVIDENCE/replay.py" cli --root "$FIXTURES" --out "$RESULTS" \
    --stock "$FFMPEG" --fate "$FATE" --published "$PUBLISHED_BUILD/vive-ffmpeg" \
    --current "$CURRENT_BUILD/vive-ffmpeg" --offset "$OFFSET_BUILD/vive-ffmpeg" \
    --window "$WINDOW_BUILD/vive-ffmpeg"
python3 "$EVIDENCE/replay.py" summary "$RESULTS/cli.tsv"
```

The command matrix uses five variants and five files, shuffled with seed 20261026 within 24 paired blocks. Each observation starts a new process, reads its PNG file and sends its RGBA output to stdout redirected to `/dev/null`. Earlier verification compares the bytes. The primary Clang observations are in `cli-clang.tsv`. The independently matched GCC 13.3 cohort in `cli-gcc.tsv` used the same generated C, with different machine code from the published Clang artifact. The stock FFmpeg ratios in `cli-summary.tsv` apply to these files and the documented standalone profile.

## Raster alone

```sh
taskset -c 42 sh "$EVIDENCE/raster.sh" "$NATIVE_C" "$BASE" "$LIMIT" "$OFFSET" "$WINDOW" "$FIXTURES" "$RASTER_OUT"
```

Run on Linux x86-64 with an isolated CPU and its SMT sibling idle. The benchmark calls the complete checked pass geometry, filters and pixel scatter. All four renderer implementations compile from checked source. It validates twenty RGB/RGBA shapes, including degenerate passes and truncated input. It then measures eight shape/channel/interlace combinations for 24 balanced blocks and repeats them with reversed object link order. The original run used Clang 18.1.3 `-O3 -march=x86-64-v3`. The raw tab-separated columns in `raster-{forward,reverse}.tsv` are width, height, channels, Adam7, block, variant, repetitions and total nanoseconds. See `raster-summary.tsv` for all paired medians and quartiles.

On 512×384 Adam7, the windowed renderer took .580×/.548× as long as the original on RGB, and .636×/.627× on RGBA for the two link orders. Relative to the source-only numeric-offset renderer it took .936×/.936× and .955×/.951×. The standalone command also includes process startup, parsing, inflating and emitting RGBA.

## Core checks

The frozen scratch compiler passed the Lean build and axiom audit over 4,700 public declarations. `Vive.Values.ByteWindows` proves representable nonempty child addresses, containment/authority, and preservation of compatible loans in the modeled machine. C generation and host pointers remain trusted. Apple Clang plus Linux GCC 13.3 and Clang 18.1.3 passed the guarded native cases with ASan/UBSan. The checked reference also ran six actual PNG filter cases. Whole raster checks passed ASan/UBSan on 20 shapes. These tests and timings exercise the standalone PNG profile.
