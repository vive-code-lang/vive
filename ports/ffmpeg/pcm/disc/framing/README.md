# DVD and Blu-ray LPCM framing

This increment applies [disc-framing.patch](disc-framing.patch) after the
[frozen disc-payload patch](../disc-pcm.patch) to FFmpeg 8.1.1. With
`--enable-libvive-disc-pcm --enable-libvive-disc-framing`, the registered DVD
and Blu-ray encoders and decoders use [framing.vive](framing.vive) for header
interpretation, packet sizing and the DVD pending-block plan.

The payload
conversion still comes from the frozen implementation.

| Callback | Checked framing behavior |
| --- | --- |
| DVD decode | Read the three-byte header, mask the frame number out of the cache key, determine the new sample format/rate/channel geometry, plan pending and direct blocks, and preserve the pending bytes in bounded storage. |
| DVD encode | Write the three-byte header, select sample blocks and frame size, enforce the bitrate limit, and calculate complete blocks and packet size for each submitted frame. |
| Blu-ray decode | Read depth, rate and channel assignment, preserve the order of partial context updates on invalid headers, and calculate complete sample frames, bytes to convert and bytes consumed. The stock decoder ignores the two-byte declared payload length. |
| Blu-ray encode | Map the native speaker mask to the wire channel assignment, set the fixed frame size, calculate the physical channel stride, and write all four header bytes including the low 16 bits of payload length. |

The native adapter owns the `AVCodecContext`, the AVFrame/AVPacket lifecycle
and FFmpeg's advertised codec capabilities. DVD keeps the cached key, previous
block size, pending count and its 96-byte pending array in the FFmpeg private
context. The returned header status tells the adapter when to invalidate
carry. The adapter obtains an AVFrame before mutating pending bytes, invokes
checked copies and payload conversions in order, and commits the corresponding
count only after each operation succeeds. It also copies the three cached DVD
header bytes into the AVPacket after allocation. Blu-ray stores its encoded
two-byte configuration tag in the private context and copies the four bytes
written by Vive into the allocated packet. Both adapters publish AV channel
layouts with the public FFmpeg layout functions and preserve stock diagnostics.

An invalid Blu-ray rate after a valid 24-bit 7.1 packet, for example, can
leave the decoder with an S16 sample format, zero rate, eight channels and
24 raw bits. The subsequent invalid-layout case clears the channels, while
the previous bitrate survives. The [state client](state.c) compares the
observable context after each public send, frame and final receive.

## Qualification

```sh
out="$PWD/.research-cache/ffmpeg/disc-framing"
python3 ports/ffmpeg/pcm/disc/framing/build.py --out "$out" --core "$PWD/core"
python3 ports/ffmpeg/pcm/disc/framing/check.py --out "$out"
```

The [checker](check.py) replays the frozen payload qualification on the framed
build. It then compares registered codecs in the independent stock and framed
builds. The recorded run used FFmpeg revision
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and the Core compiler/runtime
supplied from revision `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`.

| Check | Recorded cases |
| --- | --- |
| Public DVD headers | All 256 second-byte values, including 64 unsupported depths |
| Public Blu-ray headers | All 1,024 combinations of depth, frequency and channel-assignment code, including 60 valid combinations |
| Public initialization and recovery | 152 encoder opens, 14 recovery packets, 14 debug replays and six packets straddling forced allocation failures |
| DVD carry plan | 3,791 combinations of layout, depth, pending count and packet extent |
| Checked boundary fixtures | Seven short headers, six encoded length/wrap cases, 20 simulated big-endian Blu-ray plans, 18 guarded carry copies and 18 refused short carry targets |
| Frozen payload replay | 316 public scenarios and the zero-block DVD header-only case, 160 direct payload conversions and 320 short-view refusals |

[Results](results.json) are for arm64 macOS. The fixture checks public frame
bytes, context fields, success and error returns, and codec warning/error
messages. The big-endian plan was exercised directly. A big-endian FFmpeg
process, real disc container/player behavior, timing, and integration into
the central media build remain unmeasured.

The retained FFmpeg patch context follows its [LGPL 2.1](../../../upstream/licenses/COPYING.LGPLv2.1)
and [LGPL 3](../../../upstream/licenses/COPYING.LGPLv3) notices.
