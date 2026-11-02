# Masked difference and clamp

`maskedthreshold` reads a source and a reference image. In difference mode it chooses the lower of the source pixel and the reference after saturating subtraction. `maskedclamp` reads three images and bounds the source by a dark reference and a bright reference. The original studies exercised these filters through FFmpeg's registered callbacks and complete film commands. The two frozen Core compilers emitted identical row object text and matching instruction counts. [Results and diagnosis](RESULTS.md) [Two-input Core program](source/threshold_row.vive) · [Three-input Core program](source/clamp_row.vive)

## Run a bounded case

The product build uses Python, a C compiler, Make and the pinned Lean 4.19.0 toolchain. Callgrind is needed for marked instruction counts. Source preparation restores the exact programs and compiler modules from public Git snapshots and the checked-in deltas. If an upstream SDK is already configured, pass `--tool git-sdk=DIR` or `--tool official-sdk=DIR`.

```bash
cache=/tmp/vive-masked-filters
prepare=benchmarks/studies/ffmpeg/reservation_products/prepare.py
python3 "$prepare" stage masked-difference --cache "$cache"
python3 "$prepare" build masked-difference --cache "$cache" --cc clang-18
export VIVE_FFMPEG_CACHE="$cache"
./benchmarks/bench study ffmpeg-masked-difference-frames
./benchmarks/bench study ffmpeg-masked-difference-films
./benchmarks/bench study ffmpeg-masked-difference-instructions
./benchmarks/bench study ffmpeg-masked-difference-prefix
./benchmarks/bench study ffmpeg-masked-clamp-frames
./benchmarks/bench study ffmpeg-masked-clamp-films
./benchmarks/bench study ffmpeg-masked-clamp-width
```

Use `--arm git-saturated` or `--arm git-clamp-checked` on the build to select one product. Use `--arm saturated` or `--arm clamp-checked` on the frame and film receivers to select the same registration. The default films include two complete three-frame inputs and both file and stdin routes. Pass `--full` for the original 29 difference films or 22 clamp films. The large cases fetch FFmpeg's original R210 FATE sample, or accept a local copy with `--r210 FILE`. The receiver decodes the three original frames, constructs the horizontal and vertical references, applies the saved frame synchronization and compares every output byte. [Film inputs and graphs](source/films.json) · [Small complete-output fixtures](source/film-fixtures.tar.xz)

The ordinary callback receiver compares the whole process status and output, including refused active extents, property-allocation failures, published pixels, ownership and input release. Pass `--case KEY` for one original shape, or `--full --arm native --arm saturated --arm inverse` to compare all 198 two-input shapes on each distribution. The marked receiver encloses `process_frame` and retains complete output planes separately. When an original product archive is available, pass its extracted raw directory to the frame receiver with `--original-products DIR` to run the ordinary, sanitizer and G4 guest callbacks. Select `--first` for the first two-input registration. The page receiver admits `--cc clang-18 --cc gcc`, optional `--cross-cc aarch64-linux-gnu-gcc` and a static guest through `--qemu`. [Frame oracle](source/frame-results.json.gz) · [Protected-page client](source/guarded.c) · [Marked client](source/threshold_cost.c)

Inspect the original registered program directly when a counter moves. The following commands write the full output plane and the instruction profile to scratch. The saturated, before and after programs accept identical arguments.

```bash
role="$cache/historical/reservation-products/masked-difference/git/saturated"
HEIGHT=180 WIRE=/tmp/masked.pixels valgrind --tool=callgrind --collect-atstart=no \
  --toggle-collect=process_frame --dump-instr=yes --collect-jumps=yes \
  --callgrind-out-file=/tmp/masked.callgrind "$role/cost" gray 1 31 0 0 320 plain 0
callgrind_annotate --inclusive=yes /tmp/masked.callgrind
objdump -drwC -Mintel "$role/provider/threshold_row.o"
```

## What each compiler comparison measures

The first two-input checked worker comes from Core in the `6de45ba8` source tree. The next compiler `da760129` changes the row trip count. `5e8a1ae9` checks a captured word against the element range before selecting vector lanes. The `guarded` registration applies that compiler to the original arithmetic. The `saturated` registration changes the difference expression at `51ae90c9`. Its one-operation inverse replaces the minimum by a maximum. The native C repair and upstream original remain separate controls. [Source roles](study.json) · [Original results](history.json.gz)

The public pre- and post-unification compilers accept a destination-driven checked byte loop for each original zip declaration. The shared expansion preserves the scalar pixel functions, dispatch, per-field byte order and output written before a refusal. The frozen registered experiment links just that reissued row into the same FFmpeg member and host clients. Build it with `--tool before-core=PATH --tool after-core=PATH`. Run `./benchmarks/bench study ffmpeg-masked-difference-frozen` for a bounded marked comparison, or pass `-- --full` for all eight original shapes. The original specialized registrations remain separately selectable. [Checked expansion](checked_rows.py) · [Fixed registration build](frozen.py)

Both historical row programs and the FFmpeg patch context carry LGPL-2.1-or-later notices. Source preparation retains the upstream license directory and the repository license and notice. [FFmpeg license notices](../../../../../../ports/ffmpeg/upstream/licenses) · [Source staging](../../prepare.py)
