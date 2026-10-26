# libswresample fixed-point audio resampling

`--enable-libvive-swr` selects the checked Vive FIR when FFmpeg’s software resampler uses planar signed 16-bit samples and more than one filter tap. The ordinary `aresample` filter and public `swr_convert()` API both reach this entry. FFmpeg automatically chooses this format for some U8 conversions. Its default S16-to-S16 rate change uses float internally. Set `-af 'aresample=44100:tsf=s16p'` to select the fixed-point filter for that conversion. [Checked source](fir.vive) · [FFmpeg registration](ffmpeg.patch)

Each call receives one input plane, the filter bank, one output plane, and the current integer phase and fraction. Vive performs the signed Q15 convolution, rounding and saturation. It can interpolate adjacent phase rows. It returns the input samples consumed and the next phase and fraction. The adapter passes the same starting clock to every channel and commits the returned state after all planes succeed. The kernel checks the complete input tap window, filter rows, output capacity and returned input advance before writing the first sample. Its working state fits in scalar locals.

FFmpeg builds and owns the coefficient bank, negotiates packed or planar formats, converts samples, mixes channels, buffers input, reflects stream ends and schedules compensation. S32, float, double, libsoxr, one-tap point sampling and conversions that bypass the resampler stay on their existing paths. An accepted multi-tap call that refuses returns `AVERROR_EXTERNAL` to `swr_convert()` and the filter graph. Earlier planes in that filter invocation may have filled temporary storage. The CLI discards the failed output frame.

## Measured coverage

Results use FFmpeg 8.1.1 `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Core `fc5d5d5307b5efda65744ae73528238c06740a34` on arm64 macOS. [Qualification results](results.json)

- Seven checked profiles covered mono, stereo and six channels at 24–88.2 kHz, S16 and U8 inputs, exact and coarse phase banks, and Kaiser, Blackman-Nuttall and cubic filters. Three stock controls covered float, point sampling and unchanged-rate conversion. All ten profiles produced identical PCM bytes, packet PTS and durations across stock, production and instrumented builds, from seekable WAV and stdin. The ten outputs contain 324,199 channel samples and 55 packets per transport. An extra one-tap fractional downsampling control preserved stock output and recorded zero checked calls.
- The observed CLI recorded 352 common and 36 interpolated plane calls across file and pipe input. A closed-form clock calculation matched the input consumption, next phase and fraction of every call. Signed tones and impulse inputs exposed amplitude, interleaving and clipping differences. A four-tap cubic kernel at 2× rate matched an independent formula for 49,472 interior channel samples, including the centered impulse and both polarities.
- Fragmented public API calls converted planar stereo input to packed output and the opposite layout. Both produced 7,535 frames from 8,193 after a compensation of seven samples over 109 output samples. All 177 return counts, cumulative output counts, delays and next PTS per layout matched stock, including flush. Limiting FFmpeg allocations after context initialization produced `AVERROR(ENOMEM)`, left both output planes untouched, and a retry on the same context succeeded.
- The direct kernel matched an independent integer model on 512 filter banks and 6,305 output samples, including big-endian byte spans and clipped accumulators. ASan and UBSan covered short views, overlapping spans, aliased result words, an excessive cursor advance and zero output. A successful direct call ran with all Vive allocator hooks set to abort.
- On the tenth checked plane call of a stereo pipe transcode, the test-only interposer shortened the actual output view by one byte. FFmpeg exited with code 187 after emitting the first 30,040 bytes of the matching 45,464-byte stream. The production library has no interposer. [Test interposer](trace.c) · [Public API fixture](api_check.c)

## Reproduce

Run from the repository root. `CORE` should point to the `core/` directory of the chosen checkout, with `lake build nativeC` completed there. The test reads the release archive and writes source trees, binaries and per-case evidence under `WORK`. It requires Python 3.12+, Make, Clang, and FFmpeg’s normal build tools.

```sh
REV=fc5d5d5307b5efda65744ae73528238c06740a34
FFREV=239f2c733de417201d7ad3b3b8b0d9b63285b2b1
CORE=/absolute/path/to/checked-out/core
WORK="$PWD/.research-cache/ffmpeg/swresample-registered"
ARCHIVE="$PWD/.research-cache/ffmpeg/n8.1.1.tar.gz"
mkdir -p "$(dirname "$ARCHIVE")"
test -f "$ARCHIVE" || curl -fL "https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/$FFREV" -o "$ARCHIVE"
for mode in stock vive observed; do
  python3 ports/ffmpeg/swresample/build.py "$mode" --out "$WORK" --archive "$ARCHIVE" \
    --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" -j 4
done
python3 ports/ffmpeg/swresample/check.py --build "$WORK" --compiler-revision "$REV" \
  --native "$CORE/.lake/build/bin/nativeC" --runtime "$CORE/runtime" --results "$WORK/results.json"
```

## Provenance

The S16 accumulator and phase semantics are ported from FFmpeg’s `resample_template.c`, copyright © 2004–2012 Michael Niedermayer. The Vive port and FFmpeg patch context retain LGPL-2.1-or-later. The configure integration requires `--enable-version3` when linking the checked runtime. [Upstream fixed-point kernel](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswresample/resample_template.c) · [LGPL 2.1](../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../upstream/licenses/COPYING.LGPLv3) · [Vive licensing](../../../docs/licensing.md)
