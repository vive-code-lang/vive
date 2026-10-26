# FLAC frame outputs

`flac_frame` decodes the first native FLAC frame in `src` to interleaved signed 16-bit little-endian PCM in `dst`. It takes the channel count, sample rate, bit depth, and maximum block size from the stream metadata. A successful call writes two independent 64-bit results in declaration order. `pcmBytes` tells the host how much PCM to publish. `consumedBytes` tells it where the next compressed frame begins. [Core implementation](../../flac.vive) · [Native result ABI](../../../../core/bench/host-results/README.md)

```c
bool vive_flac_frame(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_len,
                     uint64_t channels, uint64_t rate, uint64_t bps, uint64_t max_block,
                     uint64_t *pcmBytes, uint64_t *consumedBytes);
```

The caller supplies two aligned, writable result words disjoint from one another and from both nonempty byte views. Vive publishes them only on success. The decoder validates output capacity, padding, CRCs and reconstructed sample ranges before writing the first destination byte. A refused frame therefore leaves both result words and the entire destination intact. Frame sizes are limited by the FLAC format and supplied views. There is no count-packing limit in the callback.

The checked interpreter and generated native decoder replayed the same 126 calls, including all four stereo assignments and a 65,535-sample stereo frame. On all 85 successes, the named counts and the full output buffer matched. All 41 refusals published neither result and preserved the destination. Fourteen of these calls deliberately denied an allocation. The interpreter showed all created owners released. The standalone CLI matched FFmpeg 8.1.1 on 77 encoded packet boundaries and 29,018 PCM bytes with compression levels 0, 5 and 12. The CLI and its four allocation-denial probes also ran with AddressSanitizer and UndefinedBehaviorSanitizer. [Per-case receipt](frames.json)

From the repository root, reproduce with the pinned Lean toolchain and a C compiler with ASan and UBSan support.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/reference.py --build .research-cache/ffmpeg/reference-flac
python3 ports/ffmpeg/flac_check.py --reference .research-cache/ffmpeg/reference-flac/ffmpeg \
  --sanitize --lake "$(command -v lake)" --report .research-cache/ffmpeg/flac-frames.json
```
