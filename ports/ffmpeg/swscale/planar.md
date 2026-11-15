# Planar YUV and packed RGB

The two checked Core exports convert an entire progressive 8-bit frame at its existing geometry. They accept planar YUV420P, YUV422P or YUV444P and packed RGB24, BGR24, RGB0, BGR0, RGBA or BGRA. RGB0 is the R,G,B,X layout uploaded to FFplay's SDL BGR888 texture on the tested little-endian host. Forward conversion fills the fourth byte with 255 on each converted pixel. Reverse conversion ignores it. [Public C header](planar.h).

The matrix input uses the FFmpeg `AVColorSpace` values. Unspecified, BT.470BG and SMPTE 170M (2, 5, 6) use BT.601. Code 1 selects BT.709 and code 9 selects BT.2020 non-constant luminance. The range input takes unspecified, limited or full (0, 1, 2). Unspecified resolves to limited. Chroma location accepts all seven `AVChromaLocation` values, 0 through 6. The scaler's normal reconstruction uses the declared phase and half-up chroma dimensions. FFmpeg's unscaled 4:2:0/4:2:2 direct conversion uses a common chroma pair regardless of siting. For FFplay's automatic filter, pass its post-filter location, which is unspecified unless explicitly overridden. These are integer matrix/range conversions; the API has no transfer-function, primaries or interlaced-field parameters.

## Plane addressing

Each argument contains its lowest physical byte and byte capacity. Cast the signed byte pitch to `uint64_t`. If an AVFrame starts at its logical first row and has a negative pitch, the caller obtains the lowest address by adding `(rows - 1) * pitch`. In both directions the full physical extent, `(rows - 1) * abs(pitch) + active_row_bytes`, must fit before the first write. Row padding is preserved. Y, U and V have independent pitches and signs. The host binds actual live objects of sufficient size. The generated export checks mutable overlap and publishes the output extent(s) only on success. In reverse, three distinct word outputs correspond to Y, U, V. Dimensions match the checked Y4M envelope of positive signed-int axes with `(width + 128) * (height + 128) <= 268435455`. [Checked span handling](planar_planes.vive).

For a tight Y4M 4:2:0 frame of width `w`, height `h`, the luma plane has `w*h` bytes. Each chroma plane has `ceil(w/2)*ceil(h/2)` bytes. The standalone player can pass these three slices directly and render to a preallocated RGB0 frame with its actual SDL pitch.

The independent FFplay integration compared the checked renderer with pinned FFplay across 30 file/pipe cases. It matched 11,918,010 RGB bytes at texture upload and 15,897,872 pre-present RGBA bytes over 138 pictures. The sanitizer run exercised all ten allocation positions across two odd frames. SDL ran with its capture driver on this host. [Player pixels](../play/results/checked-color/qualification.json) · [Player sanitizer and allocation checks](../play/results/checked-color/sanitize.json).

The arithmetic input selects the rounding performed by pinned stock. Zero targets the portable integer configuration with CPU optimizations disabled. One targets native AArch64 on the measured Apple M5 Max. Stock's vector path for an even-height, 16-pixel-aligned 4:2:x frame performs a different rounding from the lookup path. The same checked exports implement both. The native x86 dispatch has separate numerical paths and is outside this release's native profile.

## Observable edge behavior

In the direct 4:2:x forward path with even height and odd width, stock writes only even pairs. The checked path preserves the entire final pixel, just like stock on initialized frames. Initialize a fresh RGB output when a deterministic black edge is desired. The odd-height chroma reconstruction writes the whole active row.

The inverse native AArch64 BGR24 → limited YUV420P implementation reads one padded source row on odd-height frames if the even width is at least 16. Stock produced different active bottom-row chroma when only bytes beyond the last logical RGB row changed. The checked export refuses that specific profile before writing any plane or result word. Its portable profile uses the defined scalar last-row rule; full-range BGR24 and the other packed layouts use their checked reconstruction. Stock's direct BGR24 converter also applies one pitch to both writable chroma planes. The test compares logical pixels with canonically oriented stock chroma for that case and validates every padding byte in independently signed checked destinations.

[Forward source](planar.vive) · [Color arithmetic](planar_color.vive) · [Chroma reconstruction](planar_chroma.vive) · [Inverse source](planar_inverse.vive) · [RGB plane encoding](planar_encoding.vive).

On Linux x86-64, the portable configuration matched 7,560 guarded frames in each direction, four long or narrow frames and eight commands using stock FFmpeg. The 72 sanitizer cases denied 203 allocations individually. On a separate AArch64 Linux build under QEMU 8.2.2, the NEON configuration matched 7,560 forward and 7,532 reverse frames, four long or narrow frames and eight actual FFmpeg commands. The AArch64 export refused the other 28 reverse frames. Changing only padding in stock's 32×17 and 34×21 inputs changed 32 visible chroma bytes each. The corresponding 32×18 control changed none. [Linux portable results](results/planar/linux-x86_64.json) · [Emulated AArch64 results](results/planar/linux-aarch64-emulated.json)

The original M5 full run stopped at U[3] of a 16×12 BT.709 BGR24 frame. FFmpeg initializes its RGB dispatch once per process. In the AArch64 control, first selecting scalar conversion and then enabling NEON made that stock byte 151, while the checked native result was 150. Initializing NEON in a fresh process made the entire frame match. The checker now runs each CPU configuration in its own process. The emulated replay exercises AArch64 instructions on x86-64. A fresh full M5 run remains outstanding. [Dispatch control](results/planar/linux-aarch64-emulated.json)

Packed resizing shares the axis-weight builder. Across its 1,183 admitted cases, the updated builder and the previous Vive revision produced identical tight and padded outputs, covering 4,488,178 active bytes. A fresh native Linux stock comparison stopped on a 1×1 → 3×5 monochrome nearest resize. Both Vive revisions agreed with stock on all three visible bits of every row and differed in unused bits of the packed byte. [Packed regression and stock bytes](results/planar/packed-regression.json)

## Replay

From the repository root, use the FFmpeg 8.1.1 source at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and the retained `fc5d5d5307b5efda65744ae73528238c06740a34` Core compiler. The commands accept `--native-c` and `--stock-build` overrides. The SDL input path is the previously captured actual stock player corpus. The independent stock AVFrame and sanitizer checks also run without it.

```sh
python3 ports/ffmpeg/swscale/planar_check.py --sanitize \
  --player-fixtures .research-cache/ffmpeg/ffplay-workload/final-tests --report /tmp/planar-qualification.json
python3 ports/ffmpeg/swscale/planar_bench.py --report /tmp/planar-timing.json --tsv /tmp/planar-timing.tsv
```

The planar checker requires an explicit report path. Its `--stock-build` option names an FFmpeg build directory, unlike the packed and geometry checkers’ `--stock` executable option. Supply `--player-fixtures` when replaying the player input set.
