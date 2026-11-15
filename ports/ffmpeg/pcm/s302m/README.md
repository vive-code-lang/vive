# SMPTE 302M AES3 audio

FFmpeg registers SMPTE 302M as `s302m`, independently of the `pcm_*` names. Its optional Vive callback parses and writes the four-byte header, chooses the PCM depth, packs and unpacks the sample pairs, carries the 192-frame marker phase between encoder calls, and recognizes stereo non-PCM bursts.

FFmpeg still owns the AVCodec descriptors, frame and packet allocation, native channel layouts, error publication, and MPEG-TS muxing and demuxing. [Checked source](aes3.vive) · [Upstream decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/s302m.c) · [Upstream encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/s302menc.c)

Every 48 kHz packet contains 2, 4, 6 or 8 channels of 16-, 20- or 24-bit audio. The header declares the exact packet payload length, but FFmpeg publishes only complete channel groups at the end of that payload. A failed encode leaves the marker phase at the last accepted frame. Stereo sync detection waits for the two leading silent pairs and a complete following pair before reading the burst type. The two passthrough modes return those sample words, the drop mode consumes the packet, and the default decode-or-drop mode returns FFmpeg's unsupported-operation error on a recognized burst. The registered decoder retains those AVCodec outcomes; it does not decode embedded auxiliary codecs. [Decoder adapter](aes3_decode.h) · [Encoder adapter](aes3_encode.h)

## Qualification

A stock and a substituted build of FFmpeg 8.1.1 encoded and decoded five consecutive framesets for each of the 12 legal channel/depth combinations against an independent wire model. Packet bytes, sample data, public AVCodec state, timestamps, duration and marker phase matched, including the 65,535-byte payload limit. The test also covers malformed headers, trailing bytes, successive layout changes and all four non-PCM modes in 288 cases. An injected refusal between two accepted encoder frames preserved the earlier marker phase.

The ordinary FFmpeg command wrote the same 42,676-byte MPEG-TS stream and recovered the same 8,192 stereo samples on both builds. Native direct calls exercised 48 transfers with opposite-endian frame layouts on the same little-endian host and 168 refused preflights with unchanged source, destination and result words. Changing only the private Vive byte-reversal procedure changed precisely the predicted 1,620 encoded payload bytes and 540 decoded sample lanes through the same registered FFmpeg objects. [Raw results](registered.json)

To reproduce, use the pinned FFmpeg archive from the media port and a built Core supporting `nativeC export-many`. The qualification used Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` and FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` on Apple arm64.

```sh
base=.research-cache/ffmpeg/s302m
core=core
python3 ports/ffmpeg/pcm/s302m/build.py --out "$base" --core "$core"
python3 ports/ffmpeg/pcm/s302m/build.py --out "$base/hooks" --mode vive --test-hooks --core "$core"
python3 ports/ffmpeg/pcm/s302m/check.py --build "$base" --hooks "$base/hooks" \
  --revision "$revision" --core "$core" --out "$base/registered.json"
```

The optional configure feature is `--enable-libvive-s302m`. The patch wraps the registered encoder and decoder in their upstream translation units. It retains FFmpeg source context under the upstream LGPL terms. [Patch](s302m.patch) · [LGPL 2.1](../../upstream/licenses/COPYING.LGPLv2.1) · [LGPL 3](../../upstream/licenses/COPYING.LGPLv3)
