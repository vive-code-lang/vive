# DVD and Blu-ray LPCM payloads

FFmpeg 8.1.1 registers two disc codecs, `pcm_dvd` and `pcm_bluray`. With
`--enable-libvive-disc-pcm`, their four encoder/decoder callbacks use the
checked byte transforms in [disc.vive](disc.vive).

FFmpeg still parses or
constructs the packet header, admits formats, allocates AVFrames and AVPackets,
calculates complete blocks, and retains partial DVD blocks between packets. The
adapter checks each frame view against its owning AVBufferRef before passing it
to Vive. This family can be built independently of the ordinary linear PCM
substitutions in the parent directory.

| Format | Accepted input and output in the pinned codecs | Payload handled by Vive |
| --- | --- | --- |
| DVD decode | 16/20/24 bits, 1–8 channels, 32/44.1/48/96 kHz | Big-endian 16-bit words, paired or four-lane groups with separate low nibbles or bytes, left-aligned S32 output |
| DVD encode | S16 or S32 (16 or 24 wire bits), mono/stereo/5.1/7.1, 48 or 96 kHz, up to 9.8 Mbit/s | Matching 16/24-bit packet payloads for complete blocks |
| Blu-ray decode and encode | 16/24 bits, all ten admitted channel assignments, 48/96/192 kHz | Big-endian samples, silent physical channels for odd layouts, and 5.1/7.0/7.1 permutations |

DVD changes its high-word group from four lanes to two for mono. A change in
the DVD header's DRC or emphasis field discards a pending partial block. A
change to the low five frame-number bits preserves it. The stock Blu-ray
decoder ignores the encoded payload-size field and consumes whole sample
frames. Its 7.1 S32 encoder writes the low 24 bits of each native word. Every
other S32 layout writes the high 24 bits. The checked encoder reproduces
those packet bytes, and all decoder layouts still left-align 24-bit samples.

A one-sample 24-bit mono DVD frame has zero complete blocks. Stock enters its
sample loop with a zero block count. In the recorded build it eventually
returned the three-byte header `0c8080`, with packet duration one. The checked
encoder produces those exact bytes by transferring an empty span. When the
last frame contains one or more complete blocks, it emits those blocks and
drops the partial tail while retaining the input duration.

## Reproduce

Build `nativeC` with `lake build nativeC` inside the desired Core checkout.
The recorded run used the Core compiler/runtime supplied from revision
`e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. Both FFmpeg builds start from
the codeload archive for revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

```sh
out="$PWD/.research-cache/ffmpeg/disc-pcm"
python3 ports/ffmpeg/pcm/disc/build.py --out "$out" --core "$PWD/core"
python3 ports/ffmpeg/pcm/disc/check.py --out "$out" --probe-stock-short
```

The [public AVCodec client](api.c) sends the same native frames or unaligned
packets to each build. The [checker](check.py) compares actual packet/frame
bytes, lengths, timestamps, duration, sample properties, context metadata,
and send/receive results. Independently packed and quantized samples cover
every supported depth, rate and channel layout. Cases also exercise header
changes, DVD carry, truncated and malformed packets, the encoder bitrate
limit and final partial frames.

As a separate check, each registered codec object imports its expected Vive
symbol. Linking those same objects to a rejecting producer makes all four
callbacks return `AVERROR_EXTERNAL` with no output. With the real producer,
narrowing the actual frame buffers makes all four return
`AVERROR_INVALIDDATA`. Direct export checks exercise one-byte-misaligned
views and both frame byte orders with guard bytes, including short-input and
short-output refusals before a write.

[Results](results.json) are for native arm64 macOS. Both byte orders were
exercised through the exports. A big-endian FFmpeg process, a disc container
or player, central media-builder composition and timing remain untested.
The retained FFmpeg patch context is covered by FFmpeg's [LGPL 2.1](../../upstream/licenses/COPYING.LGPLv2.1)
and [LGPL 3](../../upstream/licenses/COPYING.LGPLv3) notices.
