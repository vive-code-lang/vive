# Bauer stereo-to-binaural filtering

FFmpeg's `bs2b` filter feeds a filtered part of each stereo channel into the
other. Surface computes the profile coefficients and runs the low-pass and
high-boost sections, retaining the previous input and two filter values per
channel. It accepts packed U8, S16, S32, float and double at 2,000–384,000 Hz.
The `default`, `cmoy` and `jmeier` profiles accept cutoff and feed overrides.

The selected build stores the coefficients and history in the FFmpeg filter
context. Surface reuses writable input frames or requests a new frame and
copies its metadata. FFmpeg owns the buffers and audio links. The native math
library supplies the exponentials and logarithm used at configuration time.
The DSP code retains libbs2b's MIT license in [COPYING.libbs2b](COPYING.libbs2b).

Build the reference with libbs2b 3.1.0 available through `pkg-config`. The
Surface build only needs the pinned FFmpeg archive and the Vive compiler.
Run from the repository root:

```sh
PKG_CONFIG_PATH="$bs2b_prefix/lib/pkgconfig" PYTHONPATH=ports/ffmpeg python3 -m avfilter.bs2b.build stock --archive "$archive" --out "$build"
PYTHONPATH=ports/ffmpeg python3 -m avfilter.bs2b.build vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/avfilter/bs2b/check.py "$build/stock/ffmpeg" "$build/vive/ffmpeg"
```

The registered check compares exact PCM, frame sizes, timestamps and checksums
across the five formats, frame boundaries, presets, overrides and rejected
configurations. For two simultaneous, different NaNs, the original C can return
either input payload depending on the target and optimization settings. The
check verifies that each output retains and quiets an input NaN and that all
preceding PCM agrees byte for byte.
