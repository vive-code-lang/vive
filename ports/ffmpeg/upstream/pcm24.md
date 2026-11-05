# Signed 24-bit PCM in FFmpeg

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../../core/runtime/README.md)

The optional `--enable-libvive-pcm24` switch replaces the encoder and decoder for `pcm_s24be` in FFmpeg 8.1.1. Three bytes on the wire represent the upper 24 bits of FFmpeg’s native S32 sample. Vive decodes by shifting left eight bits and encodes by discarding the low byte. FFmpeg owns packet boundaries, sample rate, interleaved channel order, buffer allocation and publication. Other PCM codecs retain their upstream callbacks. [Pinned FFmpeg PCM source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pcm.c) · [Checked maps](../pcm24.vive)

On a little-endian host each callback passes one complete frame or packet to Vive. On a big-endian host the adapter converts native S32 to Vive’s S32LE boundary in bounded batches on encode, or swaps the completed frame in place on decode. Both byte orders were exercised on Apple arm64, with big-endian simulated at the adapter boundary. [Callback and endian checks](../results/pcm24/upstream-callbacks.json)

## Reproduce

Build `core/.lake/build/bin/nativeC` with the repository’s Lean toolchain, then run these commands from the Vive repository root. The stock and substituted builds include MOV support for the upstream codec and seek tests.

```sh
python3 ports/ffmpeg/reference.py --build .research-cache/ffmpeg/reference-pcm
python3 ports/ffmpeg/upstream/pcm24_build.py
python3 ports/ffmpeg/upstream/pcm24_upstream_check.py --report /tmp/pcm24.json
python3 ports/ffmpeg/upstream/pcm24_probe.py --report /tmp/pcm24-callbacks.json
python3 ports/ffmpeg/upstream/pcm24_bench.py --out /tmp/pcm24-timing
```

The codec and seek FATE targets both passed. The generated MOV files were byte-identical, with 259 matching packet records and 264,600 matching decoded stereo frames. Both builds matched independent byte arrays for all 16,777,216 wire words in both directions, including every possible discarded low byte on encode. Mono, stereo and six-channel tests checked 24 CLI boundary cases and 57 direct AVCodec cases. A packet with a complete channel frame followed by an incomplete frame publishes the complete frame; FFmpeg can report the invalid remainder on the next decode. A checked refusal or short result on the complete frame publishes zero bytes. [Full-domain and FATE evidence](../results/pcm24/upstream.json)

## Measured callbacks

The historical C loop called the checked `align24` or `pack24` scalar for each sample and used the SDK’s `memcpy` macro for fixed-width unaligned transfers. On this Apple M5 Max, Clang 21 expanded the four-byte output copy to a fortified builtin and reported that the call prevented vectorization of the decode loop. The control changed only the two emitted call spellings to ISO C `(memcpy)(...)` and relinked them into the same FFmpeg binary. It preserved the input divisibility, destination capacity, alias, scalar-result and per-value checks. Both directions again matched all 24-bit values, partial packets and checked refusal cases. [Compiler and correctness evidence](../results/pcm24/upstream-memcpy-check.json)

Each table cell shows median paired elapsed time divided by the stock callback time. The three-way run used 18 blocks per case, with every ordering of the three programs occurring three times. One untimed pass checked every byte before each process timed AVCodec send, receive and output release. The channel count was one and the macOS scheduler chose the core. [Three-way raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/pcm24/upstream-memcpy-timings.tsv) · [Quartiles and per-call times](../results/pcm24/upstream-memcpy-benchmark.json)

| Direction | Samples per packet | SDK-macro / stock | Direct-call / stock |
|---|---:|---:|---:|
| Decode | 160 | 1.223 | 0.988 |
| Decode | 4096 | 2.227 | 1.013 |
| Encode | 160 | 1.004 | 0.988 |
| Encode | 4096 | 0.772 | 0.748 |

The initial two-way run used 16 paired blocks and is retained separately. The stock executable occupied 3,223,416 bytes and the original substituted executable occupied 3,223,544 bytes. The three-way diagnostic used the same `pcm.o` for both Vive variants. Only the spelling of `memcpy` in the generated map loops changed. To reproduce the historical SDK-macro control, point `pcm24_build.py --native-c` to a compiler built from `88f4d5b`, then run `python3 ports/ffmpeg/upstream/pcm24_control.py --out /tmp/pcm24-control`. [Original raw timings](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/ports/ffmpeg/results/pcm24/upstream-timings.tsv) · [Code sizes and original results](../results/pcm24/upstream-benchmark.json)

The native compiler at `04eb21d6caa04ce33c2d0eac2d6a2baf570b9be7` emitted the direct calls. Although its equivalent input-address expression had changed, the complete arm64 decode and encode objects matched the timed objects byte for byte (1,752 and 1,472 bytes respectively). Relinking the fresh archive into the original FFmpeg build produced the same 3,371,576-byte unstripped executable that passed the full-domain control. [Release comparison](../results/pcm24/upstream-release.json)
