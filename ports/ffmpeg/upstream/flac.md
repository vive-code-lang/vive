# Checked FLAC decoding in FFmpeg

The opt-in FFmpeg n8.1.1 build calls Vive from its registered FLAC decoder for streams with 4–32 bits per sample, 1–8 channels and a valid STREAMINFO block-size range. FFmpeg opens the input, schedules packets, allocates frames and selects the sample layout. Vive checks and decodes each compressed frame, including its header and footer CRCs. [Pinned FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacdec.c) · [Checked decoder](../flac.vive) [Registered wide-precision results](../results/flac/registered-precision.json)

The decoder obtains the bound from demuxer extradata or an inline STREAMINFO packet. Headerless frames, an unverified bound and FFmpeg's legacy LPC option use the stock decoder. On success, Vive returns two 64-bit counts, `pcmBytes` and `consumedBytes`. FFmpeg checks the PCM size against the allocated AVFrame and uses the compressed byte count to find the next frame. A refusal returns a decode error immediately.

Vive writes interleaved, left-aligned S16LE through 16 bits and S32LE above 16 bits. On little-endian hosts, matching packed output and matching mono planar output go directly into the AVFrame. Multichannel planar output, widening from S16 to S32 and conversion to big-endian byte order use FFmpeg's existing decode scratch. FFmpeg promotes S16 and S16P requests above 16 bits to S32 and S32P respectively. The execution results below are from little-endian Apple arm64.

## Reproduce

Build Core's `nativeC` and fetch the pinned release as described in the reference build. The following commands run from the Vive root. The default output directory is `.research-cache/ffmpeg/flac-wide-callback/`. `--samples` takes an official FATE sample tree containing the four files below. Without it, the checker runs the three self-contained codec and seek targets. [Reference build](../reference.py) · [FATE sample directory](https://fate-suite.ffmpeg.org/audio-reference/)

```sh
python3 ports/ffmpeg/upstream/flac_build.py
python3 ports/ffmpeg/upstream/flac_upstream_check.py --samples "$FATE_SAMPLES" --sanitize \
  --report .research-cache/ffmpeg/flac-wide-callback/check.json
```

The remaining targets need `chorusnoise_2ch_44kHz_s16.wav`, `luckynight_2ch_44kHz_s16.wav`, `divertimenti_2ch_96kHz_s24.wav` and `drums_2ch_44kHz_s32_wastedbits.wav` in `audio-reference/`. `--out` chooses an independent build directory. `--vive-root` selects a source checkout and runtime. `--native-c` on the builder selects the compiler. Both FFmpeg builds use the same release, compiler, encoder and decoder options. The checked build additionally selects `--enable-version3 --enable-libvive-flac` and links `libvive_flac.a`.

## Correctness

Both stock and patched FFmpeg passed 13 official FATE targets covering stereo decorrelation, fixed and LPC predictors, Rice coding, seeks, 24-bit samples and 32-bit samples with wasted bits. The public AVCodec client decoded 319 independently authored frames at all 29 depths and all eight channel counts, including every channel assignment. For S16, S16P, S32 and S32P requests, each build reproduced all expected samples, frame lengths, sample rates and channel masks. Coalescing the four stereo assignments into one packet preserved all four frames. Guards checked padding on each allocated plane. The checker also compared packet positions, timestamps, frame metadata and PCM on stock-encoded 24-bit stereo and 16-bit three-channel streams. [Registered decoder tests](flac_upstream_check.py) · [Authored frames](../flac_precision_check.py)

A refusing replacement received exactly one call for each of the 232 depth/channel combinations. The patched FFmpeg CLI also emitted no PCM when this replacement rejected stock-encoded stereo and surround files. For 32-bit, eight-channel audio, a refusal or an invalid returned count published zero frames and left the packed output or all eight planar buffers untouched. Denying the host frame allocation returned ENOMEM before the callback. Denying either of the two Vive allocations released any earlier owner and preserved the output buffers.

ASan and UBSan exercised the registered decoder, checked entry and AVCodec client, including 96 frame/layout combinations at 4, 16, 24 and 32 bits and corrupt packed and planar eight-channel frames. Both decoders rejected bad header and footer CRCs and truncation with `AV_EF_CRCCHECK | AV_EF_EXPLODE`. Default stock emitted the original samples for the tested bad footer, while Vive rejected it. A one-sample final frame succeeded and an oversized frame failed. Headerless packets, an invalid declared minimum and the legacy LPC option each decoded successfully with a forced-refusal replacement linked but never called. A default-off build compiled the patched decoder without a Vive symbol.

## Earlier PCM16 results

The earlier PCM16 reports each recorded seven direct ABI cases. With two frames in its input, the export reported 1,024 PCM bytes and 777 compressed bytes for the first frame. A bad CRC, a short output, aliased results, a result in the PCM destination or either null result left both sentinels and the destination unchanged. Both binaries used Core's `f64a225` multi-result support. The optimized candidate differed only in `flac_subframe.vive` and `flac_framing.vive`. [Bounded reader at `686ea6c`](../results/flac/upstream-counts.json) · [Optimized candidate before the partition change](../results/flac/upstream-counts-compact.json)

The [promoted decoder](../results/flac/upstream-final.json) also decoded two eight-frame LPC32 streams produced by the stock FFmpeg encoder. Each stream decoded to the original 65,536 PCM bytes in both registered decoders, including under ASan/UBSan. Both used 4,096-sample frames. With Rice partition order 6, the first partition has 32 residuals. Order 7 leaves zero residuals in that partition. RFC 9639 requires the partition size to exceed the predictor order. The equality case is supported because pinned FFmpeg writes and decodes it. [RFC 9639 §9.2.7](https://www.rfc-editor.org/rfc/rfc9639.html#section-9.2.7)

## Promoted callback timings

The promoted two-output decoder took 1.134× stock time for mono and 0.955× for stereo at 256 samples per packet. At 4,096 samples it took 1.140× and 0.941× respectively. The matched run used 12 pairs per case on Apple M5 Max and includes a separate strict-CRC stock control. The optimized decoder took 0.539–0.597× the time of the checked bounded-reader baseline across the same cases. [Raw paired observations and CRC controls](../results/flac/optimization.json)

## Original callback timings

The first paired measurement linked the checked source immediately before commit `55dce98` bounded its two unary reads. The [source delta](flac-baseline-source.patch) applied to that commit reproduces the timed native C byte-for-byte. The [original report](../results/flac/upstream.json) includes the source description, all raw times and the checked/stock output receipts. The [commit replay](../results/flac/upstream-bounded.json) records the independent FATE, API and sanitizer results for the unmodified `55dce98` export. The timing table below uses the original source.

The original profile uses the old packed-result ABI. To reproduce it, retrieve the matching adapter and checker from `705dce7`, and the codec from `55dce98`. Omitting the source patch reproduces the committed packed-output decoder. The current adapter expects two pointers.

```sh
REPLAY=$(mktemp -d)
git archive 705dce7886d374f2de9b1aadee488014af83e498 core ports/ffmpeg | tar -x -C "$REPLAY"
git archive 55dce98ac1d82f038bd700472768542fc25f92a1 core/std core/runtime \
    ports/ffmpeg/flac.vive ports/ffmpeg/flac_framing.vive ports/ffmpeg/flac_subframe.vive | tar -x -C "$REPLAY"
patch -d "$REPLAY" -p1 < "$REPLAY/ports/ffmpeg/upstream/flac-baseline-source.patch"
(cd "$REPLAY/core" && lake build nativeC)
python3 "$REPLAY/ports/ffmpeg/upstream/flac_build.py" --vive-root "$REPLAY" --out "$REPLAY/build" \
    --native-c "$REPLAY/core/.lake/build/bin/nativeC" --archive "$PWD/.research-cache/ffmpeg/n8.1.1.tar.gz"
python3 "$REPLAY/ports/ffmpeg/upstream/flac_upstream_check.py" --vive-root "$REPLAY" --out "$REPLAY/build" \
    --samples "$FATE_SAMPLES" --sanitize --profile --source-label pre-bounded-unary
```

The benchmark kept a decoder open across eight stock-encoded packets and used FFmpeg's normal frame allocator. Each observation covered 1,048,576 samples per channel. Twelve pairs per case alternated which binary ran first, with the case order shuffled each round. File reads, decoder initialization and process startup were outside the timer. It covered real `avcodec_send_packet` and `avcodec_receive_frame` calls and sampled the first and last PCM values of each channel. The output format was packed S16. Both decoders used their default CRC behavior.

| Channels | Samples per packet | Stock median (ms) | Vive median (ms) | Median paired Vive/stock | Paired IQR |
|---:|---:|---:|---:|---:|---:|
| 1 | 256 | 6.67 | 13.45 | 1.877× | 1.803–1.892× |
| 2 | 256 | 14.60 | 23.47 | 1.633× | 1.605–1.850× |
| 1 | 4,096 | 5.49 | 10.65 | 1.933× | 1.917–2.263× |
| 2 | 4,096 | 16.00 | 27.95 | 1.730× | 1.611–1.903× |

## Notices

`flac.patch` retains context from FFmpeg's `libavcodec/flacdec.c`, copyright 2003 Alex Beregszaszi, and the configure script, copyright 2000–2002 Fabrice Bellard, 2005–2008 Diego Biurrun and 2005–2008 Mans Rullgard. The decoder is LGPL 2.1 or later. The configure script retains its upstream terms. The opt-in build enables FFmpeg's version 3 licensing option. The Vive code and its adapter use the [Vive license](../../../LICENSE). The original FFmpeg terms are retained in [licenses](licenses). [Pinned FFmpeg licensing](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/LICENSE.md)

For current-source builds, `flac_build.py --vive-root` selects the Vive checkout and `--native-c` selects its compiler. Keep the historical replay checkout and its evidence separate from current-source output.
