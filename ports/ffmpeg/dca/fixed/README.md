# DTS fixed-point arithmetic

[`math.vive`](math.vive) implements every entry in FFmpeg's
`libavcodec/dcamath.h`. The arithmetic widens signed samples before
multiplication, rounds half steps toward positive infinity, narrows the
result to 32 bits, and clips PCM samples to signed 24 bits. The twelve
fixed-shift entries share the two general procedures. Clipping uses the
standard library's signed clamp. [`history.vive`](history.vive) also saves
each encoder channel's previous 512 samples for the next filter-bank frame.

The [FFmpeg patch](ffmpeg.patch) selects this header implementation with
`--enable-libvive-dca-fixed`. The original transform, bitstream, packet,
prediction and codec state machines remain in FFmpeg. The C adapter widens
arguments and returns the checked result. Both the external archive and the
co-compiled delivery build directly from Surface.

```sh
python3 ports/ffmpeg/dca/fixed/build.py /tmp/dca-provider
python3 ports/ffmpeg/dca/fixed/check.py --source "$ffmpeg" --config "$stock_build" \
    --ffmpeg "$stock_build/ffmpeg" "$vive_build/ffmpeg" --lfe-control "$lfe_control/ffmpeg"
```

The build writes `libvive_dca_fixed.a` and the headers to its output
directory. Add that directory to the FFmpeg include and link paths.
The default adapter compiles the workers in the caller's translation unit.
`--no-local-exports` selects external calls for registration and profiling.
Enable the `dca` encoder, decoder and parser, raw DTS demuxing/muxing,
signed 16-bit PCM input, and signed 32-bit PCM output for the CLI test.

The scalar test compares the pinned implementation, an unedited
[Clang-AST lift](../../authoring/lift/README.md), and `math.vive` on the
same 15,246 input tuples. These cover signed narrowing, clipping boundaries,
rounding ties, negative operands, nonpositive shifts and products at the
32-bit extremes. The history test checks every input-to-output lane of a 5.1
frame. The optional CLI test compares mono and stereo DTS packets byte for
byte against stock, then compares every decoded sample in both the ordinary
and forced fixed-point decoder, with ADPCM prediction both enabled and disabled.

For the 5.1 encoding control, build the same FFmpeg configuration from stock
source with [`native-lfe-history.patch`](native-lfe-history.patch). The pinned
encoder's full-band reorder table holds five input lanes followed by `-1`.
Its history loop uses the sentinel as the LFE lane, reads one sample before
the frame, and stores the wrong LFE history. The corrected C control and the
Surface port select the LFE input from FFmpeg's dedicated `lfe_index` table.
The decoder comparison can still use unmodified stock for every layout.

For a lossless decoding check, use the FFmpeg FATE
[24-bit 7.1 DTS-HD MA sample](https://fate-suite.ffmpeg.org/dts/master_audio_7.1_24bit.dts).
Decode with `ffmpeg -f dts -i sample.dts -c:a pcm_s32le -f s32le output.pcm`.
On Apple M5 Max, both Surface delivery forms matched all 19,202,048 PCM
bytes from the pinned stock decoder, with and without `-flags +bitexact`.

FFmpeg's DTS header was written by foo86 in 2016. Its clipping primitive
comes from Michael Niedermayer's `libavutil/common.h`. Both are distributed
under [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1).
The encoder history comes from `dcaenc.c` by Alexander E. Patrakov, Benjamin
Larsson and Xiang Wang under the same license.
