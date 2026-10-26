# Horizontal flip qualification

The public `vive-ffmpeg -vf hflip` matched pinned FFmpeg 8.1.1 and an independent coordinate reversal on macOS arm64. The ordinary and ASan/UBSan runs each passed 20 byte comparisons, nine real error or unsupported cases and three injected row failures. Their fixture, byte, status and custody records matched. [Ordinary receipt](macos-arm64.json) · [Sanitized receipt](macos-arm64-sanitized.json)

| Input | Frames | Output bytes | Checked rows across all frames |
| --- | ---: | ---: | --- |
| RGB24 QTRLE, 37×23, with separate PCM audio | 13 | 33,189 | 299 RGB |
| YUV420P MPEG-4, 35×23, with seven B pictures | 12 | 14,844 | 276 Y, 144 U, 144 V |
| Lossless YUV420P, 5×5, with 3×3 chroma planes | 3 | 129 | 15 Y, 9 U, 9 V |
| Bottom-up RGB24 QuickTime, 5×3 | 3 | 135 | 9 RGB |

For each plane and destination coordinate `(x,y)`, the oracle reads the complete pixel at `(width-1-x,y)`. The lossless fixtures use authored source pixels. The lossy MPEG-4 fixture uses stock's decoded frames in display order. Its final picture arrived after the checked driver flushed the decoder. The QuickTime fixture stores rows bottom-up with nine distinct nonzero padding bytes across its three frames. The decoder exposed a real first-plane stride of −16 for a 15-byte visible row.

The suite checked file and pipe input/output, zero and partial limits, and unfiltered output on all four inputs. The truncated QTRLE input returned the same five complete reflected frames as stock before failure. A closed pipe failed on the real sink, including an `EPIPE` at close for the one-frame case. Each traced input, decoder, output, packet and frame was released. Injecting a failure before selected RGB, luma and chroma row calls verified that earlier complete frames survive and the rejected frame is withheld.

The existing unfiltered transcode suite also ran on the same four binaries. Its ordinary and sanitized runs each passed 15 byte comparisons, 15 real negative cases and 21 injected failures. Sanitizers covered the generated Vive C and client adapter. The prebuilt FFmpeg archives retained their original flags.

## Replay

The timed release used the hand-written Vive loops for RGB triples and planar bytes. A second arm replaced only that row with independently authored C. The paired command and isolated-row timings have different boundaries. [Measured Vive row](https://github.com/vive-code-lang/vive/blob/abffd1d6fa7d217657169c0d8a30acccc1e43e0b/ports/ffmpeg/hflip.vive) · [Native C control, source size and timings](bench.md)

The application and both public CLI checkers came from Git archive `abffd1d6fa7d217657169c0d8a30acccc1e43e0b`. The Core compiler and paired built-in FFmpeg libraries came from `3859745a7f5d4e7df23629f502516a61c447a75a`. The FFmpeg source pin was `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

```sh
revision=abffd1d6fa7d217657169c0d8a30acccc1e43e0b
archive=.research-cache/ffmpeg/releases/$revision
suite=.research-cache/ffmpeg/vive-media-windows-builtin
checks=$archive/ports/ffmpeg/transcode
out=ports/ffmpeg/results/transcode/hflip

python3 "$checks/hflip_check.py" --stock-build "$suite/stock" --ffmpeg-build "$suite/vive" \
    --public "$archive/public/vive-ffmpeg" --diagnostic "$archive/diagnostic/vive-ffmpeg" \
    --source-revision "$revision" --report "$out/macos-arm64.json"
python3 "$checks/hflip_check.py" --stock-build "$suite/stock" --ffmpeg-build "$suite/vive" \
    --public "$archive/public-sanitized/vive-ffmpeg" --diagnostic "$archive/diagnostic-sanitized/vive-ffmpeg" \
    --source-revision "$revision" --sanitize --report "$out/macos-arm64-sanitized.json"
```
