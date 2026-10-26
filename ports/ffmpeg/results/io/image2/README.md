# Numbered-image reader file descriptors

Pinned FFmpeg 8.1.1 leaked one file descriptor per query on two image2 error paths. After opening a numbered image, the demuxer could return directly when probing the format failed or when the input exceeded the maximum packet size. The Vive-backed build returns those same errors through FFmpeg’s existing cleanup label. That label closes each locally opened image handle and leaves the caller-owned input handle for its owner. [Source patch](../../../upstream/img2dec-local-close.patch)

Each case ran eight times in one process. Every query opened the numbered sequence, read one packet, freed the packet, closed the input, and counted open descriptors. Each case started a fresh process. The macOS test linked the same probe to fresh stock, the previous unpatched Vive-backed libraries, and the repaired build. The valid PPM contained one RGB pixel and every successful read returned its complete 14-byte packet. The oversized fixture was a 2,147,483,648-byte sparse file with zero allocated data bytes.

| Sequence | Packet result | Stock and earlier hybrid FD growth after eight queries | Repaired hybrid FD growth |
| --- | --- | ---: | ---: |
| Empty numbered PIX | `AVERROR_EOF` (−541478725) | 8 | 0 |
| Oversized numbered PPM | `AVERROR_INVALIDDATA` (−1094995529) | 8 | 0 |
| Valid numbered PPM | Success (0) | 0 | 0 |

Terra Research produced the two-branch repair and ran the Linux reference experiment. It replaced `img2dec.o` in a copy of the stock `libavformat.a`, then linked the same probe to the two archives. Terra Validation repeated the test on the previous and incrementally repaired full Linux hybrids. Both records retain the original query numbers, return codes and post-close descriptor counts. [Linux stock archive observations](linux-relink.json) · [Linux hybrid observations](linux-hybrid.tsv)

The macOS run built both complete builtin profiles from the pinned archive using Apple clang on arm64. All registered component names matched. Both `ffprobe` executables exited zero and reported no packet for the malformed files; the in-process calls exposed the distinct error codes in the table. Both `ffmpeg` executables decoded the valid pixel to RGB `01 02 03`. The paired pipeline comparisons also passed, including the registered QuickTime Animation decoder and FLAC encoder refusal controls. [macOS observations](macos-arm64.json) · [macOS object, archive, registry, and pipeline receipt](macos-build.json)

## Reproduce on macOS or Linux

Build the pinned stock and Vive-backed libraries in a new directory, then link the same test process to each. The report records each observation, including the post-close count and its difference from the starting count. The counter’s own directory descriptor is present in both snapshots. Supply `--prior-hybrid PATH` to include an existing unpatched hybrid in the comparison.

```sh
OUT=.research-cache/ffmpeg/vive-media-img2dec-close-builtin
python3 ports/ffmpeg/upstream/media_build.py --profile builtin --out "$OUT" \
  --native-c core/.lake/build/bin/nativeC
python3 ports/ffmpeg/results/io/image2/check.py \
  --stock "$OUT/stock" --fixed "$OUT/vive" --report /tmp/image2-fds.json
```

The pinned source is FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The repaired `libavformat/img2dec.c` retains its FFmpeg copyright notices for Fabrice Bellard (2000–2002) and Michael Niedermayer (2004), and its LGPL-2.1-or-later license. The new test is a portable adaptation of Terra Research’s descriptor probe. [Pinned upstream source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/img2dec.c) · [Retained FFmpeg license](../../../upstream/licenses/COPYING.LGPLv2.1) · [Probe](probe.c)
