# FFmpeg IMA WAV 4-bit decoding

The optional `--enable-libvive-ima` setting selects Vive inside the registered `adpcm_ima_wav` decoder in FFmpeg n8.1.1. FFmpeg validates channels and packet geometry, allocates its S16P frame, and controls packet consumption and timestamps. The C adapter passes the exact complete-block prefix and one independently allocated plane at a time to the checked `decode_ima_wav_plane` export. It checks the reported byte count and normalizes S16LE output to native order on big-endian hosts. Refusal discards the frame. The original decoder handles 2-, 3- and 5-bit streams, and the encoder is upstream FFmpeg. [Pinned decoder source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/adpcm.c)

## Reproduce

Use the [upstream build prerequisites](README.md) and the pinned `.research-cache/ffmpeg/n8.1.1.tar.gz` archive. Build Core's `nativeC` before running these commands from the repository root.

```sh
python3 ports/ffmpeg/upstream/ima_build.py
IMA=.research-cache/ffmpeg/vive-ima-substitution
mkdir -p "$IMA/fate-samples/qt-surge-suite"
curl -fL https://fate-suite.ffmpeg.org/qt-surge-suite/surge-2-16-L-ms11.mov \
  -o "$IMA/fate-samples/qt-surge-suite/surge-2-16-L-ms11.mov"
python3 ports/ffmpeg/upstream/ima_check.py --samples "$IMA/fate-samples" \
  --profile --report "$IMA/results.json"
```

Both builds run the upstream encoder/decoder, trellis, and two WAV-seek FATE cases. `--samples` also runs `fate-adpcm-ima_wav-stereo` on the original upstream MOV. The check encodes 17 distinct blocks with FFmpeg for each of four mono/stereo and block-size combinations. Both decoders must produce identical PCM. A public AVCodec test supplies separately allocated planes, groups two blocks in a packet, and verifies that each decoded frame preserves its S16P format, channel order, sample count and padding. Header-only final blocks recover their predictors, and files with a trailing unconsumed byte reproduce stock’s partial PCM and error. A synthetic big-endian case checks independent, unaligned plane views and their guard bytes. A separately relinked FFmpeg executable injects refusal and a short result at each reachable output plane. Six 2-/3-/5-bit mono/stereo fixtures must stay on the original path, including when the test substitute is set to refuse every call. [Official FATE sample directory](https://fate-suite.ffmpeg.org/qt-surge-suite/)

## Recorded profile

The [portable result](ima-results.json) includes build settings, FATE cases, checks, and raw timings. On Apple M5 Max, the native AVCodec test timed 48 cycles of 17 packets with default FFmpeg frame allocation, a persistent decoder context, and 12 paired observations per case. Results are wall times for `avcodec_send_packet` / `avcodec_receive_frame`, with packet construction and process startup outside the interval. Values below are median Vive / stock time with the middle half of paired observations.

| Channels | Block bytes | Median | Paired IQR |
|---:|---:|---:|---:|
| 1 | 32 | 0.875× | 0.836–0.894× |
| 2 | 32 | 1.000× | 0.949–1.320× |
| 1 | 1,024 | 0.619× | 0.585–0.821× |
| 2 | 1,024 | 1.031× | 0.987–1.123× |

## Notices

`ima.patch` retains context from the pinned FFmpeg configure script and `libavcodec/adpcm.c`. The latter credits the FFmpeg project (2001–2003) and its named contributors. The configure script credits Fabrice Bellard (2000–2002), Diego Biurrun (2005–2008), and Mans Rullgard (2005–2008). The opt-in build uses FFmpeg's version 3 licensing option. The checked Vive port and its adapter use the [project license](../../../LICENSE). The original upstream terms remain available in [licenses](licenses). [FFmpeg license](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/LICENSE.md)

The IMA builder supports stock and Vive configurations through `--mode`; use the same archive for both. The checker additionally needs the external FATE sample tree named in the reproduction command.
