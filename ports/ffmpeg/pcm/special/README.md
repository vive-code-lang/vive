# D-Cinema, SGA, VIDC, LXF and scaled PCM

The optional FFmpeg patch replaces the sample conversions of six registered decoders and the two encoders supplied for these formats by FFmpeg 8.1.1.

FFmpeg retains codec descriptors, allocation, timestamps, framing and incomplete-packet policy. Each checked call reads one packet span and writes one frame plane, or does the reverse. [Vive sample code](samples.vive) · [Adapter](special_pcm.h) · [Pinned FFmpeg codec](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pcm.c)

| Registry name | Direction | Checked conversion |
| --- | --- | --- |
| `pcm_s24daud` | Encode, decode | Reverse the 16 significant bits. Encoding clears the sync bits in the 24-bit big-endian word; decoding ignores the unused top and bottom nibbles. |
| `pcm_sga` | Decode | Convert signed magnitude to a native U8 lane, including both encodings of zero. |
| `pcm_vidc` | Encode, decode | Expand the sign, segment and fraction to S16. The pinned encoder's adjacent-code midpoints produce only five codes across all 65,536 signed input values. Its zero bucket spans 0 through 3. |
| `pcm_lxf` | Decode | Read two 20-bit words from each five-byte little-endian block and expand both to native S32P by repeating their high twelve bits. Each channel has its own plane. |
| `pcm_f16le`, `pcm_f24le` | Decode | Read little-endian IEEE binary32 and scale it by `2^(1 − bits_per_coded_sample)`. The checked word arithmetic implements subnormal rounding to nearest even, signed zero, infinity and quieting of signaling NaNs. FFmpeg admission accepts depths 1 through 24. |

The scale field describes a binary32 stream for both registrations. Kinds such as IEEE binary16 use different representations. The code matched the stock Apple arm64 implementation over boundary values and NaN payloads for all 24 legal scale depths. The direct checks also exercised big-endian output layouts on that machine. [Per-format qualification](registered.json)

## Build and check

Use the pinned FFmpeg archive already used by the other media ports. Set `core` to the built Vive Core at or after `e7c2ebc4`, which supports the finite layout parameters in `samples.vive`.

```sh
base=.research-cache/ffmpeg/special-pcm
core=core
python3 ports/ffmpeg/pcm/special/build.py --out "$base" --core "$core"
python3 ports/ffmpeg/pcm/special/build.py --out "$base/hooks" --core "$core" --mode vive --test-hooks
python3 ports/ffmpeg/pcm/special/check.py --build "$base" --hooks "$base/hooks" \
  --core "$core" --report "$base/registered.json"
```

The registered public AVCodec fixture matched pristine FFmpeg and independent wire arithmetic for 2,517,043 decoded and 131,886 encoded sample lanes. The significant 20-bit domain occurs in full in each of LXF's two field positions, and the DAUD and VIDC encoders cover every S16 input. All eight codec directions refused a shortened destination; both encoders also rejected genuinely short input AVBufferRefs. Twelve incomplete packets matched stock, as did four invalid float-depth initializations. All 13 exports passed direct alignment and span checks, with 36 refusals preserving the input, destination and output-count canaries. A source-only intervention changed the expected bit in every one of 144 sample lanes across the eight registered directions.

The combined test linked G.711, S24BE, linear and special PCM using the common configure merge, in that source-patch order. The same `pcm.o` on arm64 imported 34 checked symbols, including seven used by this family on little-endian hosts. Both endianness variants of the checked operations were exercised directly. To repeat against an instrumented combined build, add `--combined "$combined/vive" --legacy-stock "$legacy/stock"` to the qualification command. [Patch](special-pcm.patch) · [LGPL 2.1](../../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../../upstream/licenses/COPYING.LGPLv3)
