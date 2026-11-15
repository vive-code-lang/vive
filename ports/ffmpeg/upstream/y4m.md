# YUV4MPEG2 inside FFmpeg

`--enable-libvive-y4m` selects checked Vive code in the registered YUV4MPEG2 demuxer and muxer. FFmpeg owns AVIO, packet allocation, stream registration, rational time bases and strided AVFrames. The default configuration builds the upstream format implementation. Both builds use FFmpeg 8.1.1 at commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Upstream demuxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/yuv4mpegdec.c) · [Upstream muxer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/yuv4mpegenc.c)

The checked input profile requires positive width, height and frame rate, progressive `Ip`, and explicit `C420`, `C420jpeg` or `C420mpeg2`. It preserves centered or left chroma siting, sample aspect ratio, and unspecified, limited or full color range. Frame tags and unknown vendor extensions preserve packet bytes. Other subsampling, PAL-DV, interlacing, implicit format/rate and unrecognized color-range values go through FFmpeg's original parser. Once the checked profile is selected, a checked refusal is returned to FFmpeg.

For supported output, Vive writes the stream header and frame marker. FFmpeg copies raw packets or writes each AVFrame plane using its actual signed stride and the row geometry from Vive. The chroma planes round up along both axes, so a 5×3 frame contains 15 luma bytes and six bytes in each chroma plane.

FFmpeg's demuxer calculates packet timestamps using the physical marker offset divided by the nominal untagged packet size. In a 1×1 stream with long frame tags, stock and substituted FFprobe both reported packet PTS `0, 3, 4`, duration one and time base `1001/30000`. Vive also computes the forward or backward seek byte offset. The standalone rawvideo command emits pixel data without a packet timestamp channel.

## Reproduce

Build `nativeC` in `core/` and fetch the reference archive with `python3 ports/ffmpeg/reference.py`. From the repository root, run:

```sh
python3 ports/ffmpeg/upstream/y4m_build.py
python3 ports/ffmpeg/upstream/y4m_upstream_check.py --report /tmp/y4m-format.json
python3 ports/ffmpeg/upstream/y4m_probe.py --report /tmp/y4m-callbacks.json
```

To exercise the patched tree with Vive disabled, build it with `y4m_build.py --mode patched-default`, then add `--default-build .research-cache/ffmpeg/vive-y4m-substitution/patched-default` to `y4m_upstream_check.py`. This checks both registered objects for zero Vive references and repeats the FATE, packet and mux comparisons.

The first check runs the unmodified upstream `fate-lavf-y4m` and `fate-seek-lavf-y4m` on both builds. The resulting 3,801,828-byte FATE file was byte-identical. Nine streams covered 33 packets, each checked over a file and a pipe, including packet data, PTS, DTS, duration and file position. Eighteen wrapped-frame and raw-packet mux cases compared complete output bytes. A linked AVFormat fixture also sent padded positive, negative and mixed-sign AVFrame strides through the actual muxer and checked every byte of its output.

The second check relinks separate diagnostic binaries and exercises all eight Vive exports through FFmpeg's registered callbacks. It verifies refusal and incorrect output lengths, and checks that out-of-profile media still works with downstream Vive callbacks armed to fail. The actual LIMITED-range FATE file used the checked packet and seek paths. Denying its first packet returned `AVERROR_INVALIDDATA` with no packet bytes published.

The format checker compares externally visible container behavior; the probe inspects callback dispatch. Keep both reports when changing registration or host adapters.
