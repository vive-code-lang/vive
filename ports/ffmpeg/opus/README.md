# Opus identification and packet framing

The checked parser reads a version-1 `OpusHead` with channel mapping family zero. It publishes the mono/stereo channel count, pre-skip, original input rate and signed Q8 output gain. A packet call takes a borrowed byte range, validates the TOC and all frame/padding lengths, and returns the coded duration at 48 kHz.

The largest packet duration is 5,760 samples and each coded frame is at most 1,275 bytes. Empty frame payloads can represent discontinuous transmission. The caller’s scalar results are untouched on refusal. [Checked implementation](packet.vive) · [C signatures](packet.h) · [Opus packet framing](https://www.rfc-editor.org/rfc/rfc6716.html#section-3) · [Identification header](https://www.rfc-editor.org/rfc/rfc7845.html#section-5.1)

The Matroska reader and Ogg selector both import the same identification header. `opus_toc` reports the coded duration from the first one or two bytes when Ogg packet inspection needs FFmpeg’s permissive behavior. `opus_packet` additionally validates the complete framing for Matroska. Each container retains its own timestamps and trim rules. Waveform decoding remains in the independent native decoder used by the qualification suite. [Matroska](../matroska/README.md) · [Ogg](../ogg/README.md)

```sh
python3 ports/ffmpeg/opus/check.py --native-c "$NATIVEC" --runtime "$CORE/runtime" \
  --stock-build "$FFMPEG_STOCK" --work "$WORK/opus" --report "$WORK/opus.json"
```

The grammar fixture checks every TOC configuration, all framing modes, both stereo-bit values, bounded views, signed gain and the published results after refusal. It cross-checks packet duration with the registered FFmpeg 8.1.1 Opus parser. Two malformed code-3 packets exercise differences in the reference parser. It accepts an implied end frame longer than 1,275 bytes and a CBR packet with more declared padding than remaining input. Both are refused here. [Recorded direct comparisons](results.json) · [Test driver](check.py) · [FFmpeg 8.1.1 parser](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/opus/parse.c)
