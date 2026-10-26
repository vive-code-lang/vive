# FLAC frame outputs

`flac_frame` decodes the first native FLAC frame in `src` to interleaved little-endian signed PCM in `dst`. Source depths through 16 use left-aligned S16 and greater depths use left-aligned S32. It takes the channel count, sample rate, bit depth, and maximum block size from the stream metadata. A successful call writes two independent 64-bit results in declaration order. `pcmBytes` tells the host how much PCM to publish. `consumedBytes` tells it where the next compressed frame begins. [Standalone precision checks](standalone-precision.json) · [Registered precision checks](registered-precision.json) · [Core implementation](../../flac.vive) · [Native result ABI](../../../../core/bench/host-results/README.md)

```c
bool vive_flac_frame(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                     uint64_t channels, uint64_t rate, uint64_t bps, uint64_t max_block,
                     uint64_t *pcmBytes, uint64_t *consumedBytes);
```

The caller supplies two aligned, writable result words disjoint from one another and from both nonempty byte views. Vive publishes them only on success. The decoder validates output capacity, padding, CRCs and reconstructed sample ranges before writing the first destination byte. A refused frame therefore leaves both result words and the entire destination intact. Frame sizes are limited by the FLAC format and supplied views. There is no count-packing limit in the callback.

The checked interpreter and generated native decoder replayed the same 145 calls, including all four stereo assignments and a 65,535-sample stereo frame. All 102 successes returned matching named counts and output bytes. All 43 refusals preserved the destination and published neither result, including 14 deliberate allocation denials. The interpreter showed all created owners released. The standalone CLI matched FFmpeg 8.1.1 on 93 encoded packet boundaries and 160,090 PCM bytes with compression levels 0, 5, 8 and 12. The CLI and its four allocation-denial probes also ran with AddressSanitizer and UndefinedBehaviorSanitizer. [Per-case receipt](frames.json)

### An empty first LPC partition

FFmpeg 8.1.1 can encode a first residual partition whose size equals the predictor order. Every position in that partition is then a warm-up sample. Vive accepts this deliberate FFmpeg extension and moves to the following partition after consuming the empty partition’s Rice parameter, or its escape marker and five-bit literal width. A smaller partition or a block that cannot divide evenly into partitions still fails. RFC 9639 requires a partition strictly larger than the predictor order. [RFC 9639 §9.2.7](https://www.rfc-editor.org/rfc/rfc9639.html#section-9.2.7) · [FFmpeg encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacenc.c#L752-L757) · [FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacdec.c#L250-L280)

The regression generates 32,768 mono S16 samples using `(i * 33 % 20000) - 10000`, then encodes eight 4,096-sample frames with Levinson LPC order 32. At compression level 8, FFmpeg’s default partition order is 7 for every frame, leaving zero first-partition residuals. Setting `-max_partition_order 6` yields 32 first-partition residuals on the same signal. Stock FFmpeg and Vive each reproduce all 65,536 PCM bytes from both encodes. In the first default packet, the empty Rice parameter starts at bit 1063 and the next partition starts at bit 1067. Replacing it with an escaped parameter moves that next partition to bit 1072 without changing any decoded sample.

On Linux x86-64, the registered decoder at `fba61b1` and its stock control each passed all 13 FATE targets and matched all expected samples from the two 65,536-byte files and an independently constructed 8,192-byte escaped frame. The ASan/UBSan client exercised 16 layouts, eight corrupt packets and two LPC32 partition cases. On supported checked paths it put the first output guard directly after the logical samples. For stock and unsupported shapes it guarded beyond FFmpeg's permitted aligned frame payload. [Linux registered decoder run](upstream-linux-fba61b1.json) · [Independently reconstructed packets](heldout-linux-fba61b1.json)

From the repository root, reproduce with the pinned Lean toolchain and a C compiler with ASan and UBSan support.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/reference.py --build .research-cache/ffmpeg/reference-flac
python3 ports/ffmpeg/flac_check.py --reference .research-cache/ffmpeg/reference-flac/ffmpeg \
  --sanitize --lake "$(command -v lake)" --report .research-cache/ffmpeg/flac-frames.json
```
