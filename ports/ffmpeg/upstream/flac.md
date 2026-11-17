# FLAC decoding in FFmpeg

With `--enable-libvive-flac`, FFmpeg 8.1.1 registers a Surface decoder for FLAC. It accepts bare or wrapped STREAMINFO, inline metadata, and headerless frames with explicit rate and precision. Surface owns packet handling, stream state, sample reconstruction, channel decorrelation and packed or planar output. The adapter binds those operations to libavcodec’s allocator, AVFrame buffers, channel layouts and logs. [Packet controller](../flac_decode_packet.vive) · [Header policy](../flac_decode_header.vive) · [Frame decoder](../flac.vive) · [Output planes](../flac_decode_output.vive) · [Registration adapter](flac_frame.h)

FFmpeg always validates the header CRC. Its default decoder ignores the footer CRC. `crccheck` or `compliant` reports footer mismatches, and adding `explode` rejects the frame before it reaches the caller. `use_buggy_lpc` selects the legacy 32-bit prediction behavior. The standalone `flac_frame` API keeps its strict RFC checks, including the footer, alignment padding and reconstructed sample ranges. [Prediction](../flac_subframe.vive) · [Pinned upstream implementation](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacdec.c)

On malformed input a reconstructed sample can exceed its declared precision. For example, FFmpeg on Xeon writes 32,768 as 32,767 when its packed S16 stereo kernel saturates. With `-cpuflags 0` the same decoder writes −32,768. Surface uses the negotiated sample format and FFmpeg’s configured and enabled kernels to reproduce both outputs. [Sample conversion](../flac.vive) · [Pinned x86 kernels](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/x86/flacdsp.asm)

## Reproduce

Build Core's `nativeC` and fetch the pinned release as described in the reference build. The following commands run from the Vive root. The default output directory is `.research-cache/ffmpeg/flac-wide-callback/`. `--samples` takes an official FATE sample tree containing the four files below. Without it, the checker runs the three self-contained codec and seek targets. [Reference build](../reference.py) · [FATE sample directory](https://fate-suite.ffmpeg.org/audio-reference/)

```sh
python3 ports/ffmpeg/upstream/flac_build.py
python3 ports/ffmpeg/upstream/flac_upstream_check.py --samples "$FATE_SAMPLES" --sanitize \
  --report .research-cache/ffmpeg/flac-wide-callback/check.json
```

The remaining targets need `chorusnoise_2ch_44kHz_s16.wav`, `luckynight_2ch_44kHz_s16.wav`, `divertimenti_2ch_96kHz_s24.wav` and `drums_2ch_44kHz_s32_wastedbits.wav` in `audio-reference/`. `--out` chooses an independent build directory. `--vive-root` selects a source checkout and runtime. `--native-c` on the builder selects the compiler. Both FFmpeg builds use the same release, compiler, encoder and decoder options. The checked build additionally selects `--enable-version3 --enable-libvive-flac` and links `libvive_flac.a`.

The registered tests compare the pinned header functions, public AVCodec packet handling, all sample depths from 4 to 32 bits, all eight channel counts, output planes, predictor compatibility, allocation failures and six CRC flag combinations. On M5 Max and Xeon, stock and Surface each passed all 13 FATE targets and decoded 1,276 precision and layout cases. The header workers matched 131,072 frame headers and 1,792 STREAMINFO inputs. ASan and UBSan passed on the registered callback and checked roots. Xeon passed the same 13 FATE targets and precision cases. Packed-S16 controls exercise malformed out-of-precision samples under native, scalar and SSE2-only dispatch. [Public API tests](flac_upstream_check.py) · [Header oracle](flac_decode_header_check.c)

For a separate interoperability check, pass the two executables and an extracted IETF CELLAR corpus to the runner below. On M5 Max and Xeon all 97 exit-code and PCM comparisons matched across 86 files. Both decoders rejected the same midstream bit-depth change after returning 557,056 identical PCM bytes. [Corpus runner](flac_corpus_check.py) · [Test files at the measured revision](https://github.com/ietf-wg-cellar/flac-test-files/tree/aa7b0c6cf32994c106ae517a08134c28a96ff5b2)

```sh
python3 ports/ffmpeg/upstream/flac_corpus_check.py "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg" "$CELLAR"
```

## Earlier bounded-profile results

The following receipts and timings describe the earlier decoder, which selected a bounded STREAMINFO profile and always checked both CRCs.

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

The original profile uses the old packed-result ABI. To reproduce it, retrieve the matching adapter and checker from `705dce7`, and the codec from `55dce98`. Omitting the source patch reproduces the committed packed-output decoder. The two-result bounded-profile adapter expects two pointers.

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

`flac.patch` retains context from FFmpeg's `libavcodec/flacdec.c`, copyright 2003 Alex Beregszaszi, and the configure script, copyright 2000–2002 Fabrice Bellard, 2005–2008 Diego Biurrun and 2005–2008 Mans Rullgard. The decoder is LGPL 2.1 or later. The configure script retains its upstream terms. The opt-in build enables FFmpeg's version 3 licensing option. The packet controller, FFmpeg header policy, registered LPC compatibility logic and registration adapter retain their FFmpeg notices. Original Vive contributions use the project license. [Vive license](../../../LICENSE) · [FFmpeg license texts](licenses). [Pinned FFmpeg licensing](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/LICENSE.md)

For current-source builds, `flac_build.py --vive-root` selects the Vive checkout and `--native-c` selects its compiler. Keep the historical replay checkout and its evidence separate from current-source output.
