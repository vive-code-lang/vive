# Checked video transcode qualification

The later filtered command passed the same unfiltered suite and separately matched odd planar and negative-stride RGB images against stock. The typed media interface also got shorter while producing identical generated C and optimized objects. [Filtered command](hflip/) · [Source and object comparison](ergonomics/) · [Rebuilt library and application revisions](../combined/windows/)

The public FFmpeg-linked `vive-ffmpeg` passed 15 byte comparisons, 15 real error or unsupported cases and 21 injected failures on macOS arm64. Repeating the suite with ASan and UBSan produced identical fixture, byte, status and trace records. The pinned stock `ffmpeg` and `ffprobe` were separate executables. [Ordinary run](macos-arm64.json) · [Sanitized run](macos-arm64-sanitized.json)

| Input | Independent oracle | Full checked decode |
| --- | --- | --- |
| 37×23 RGB24 QTRLE with PCM audio at stream 0 | All 13 frames matched the authored RGB. The MOV contained three keys, seven partial-line deltas and three duplicate packets. | 33,189 bytes. The decoder returned send-side EAGAIN 12 times across six retained packets. All six were accepted on retry. |
| 35×23 YUV420P MPEG-4 with seven B pictures | All 12 display-order frames matched stock. The final packet carried PTS 10,240. Stock then emitted pictures at PTS 10,240 and 11,264. | 14,844 bytes. The decoder returned send-side EAGAIN 10 times across five retained packets. One picture arrived after the accepted flush. |

Both full runs observed a native receive-side EAGAIN before flushing and decoder EOF afterward. Neither returned EAGAIN from the flush call. The frames had native first-plane strides of 144 and 64 bytes respectively. A third MOV marked a second video track as default. `-map 0:v:0` still emitted the first video's known RGB bytes.

The truncated MOV cut through its sixth video packet. Both stock and Vive failed after publishing the same five complete frames. A closed pipe returned an error after all five tracked resources were released. With a one-frame limit, stdio buffered 2,553 bytes and `fclose` returned `EPIPE`. The checker tracked each input, decoder, sink, packet shell and frame shell by native identity, and checked release of each populated shell. The injected cases exercised separate acquisition, receive, write, release and destruction failures.

Sanitizer instrumentation covered the generated Vive C and C client. The existing FFmpeg archives retained their original build flags. This Apple Clang runtime reported that LeakSanitizer was unavailable. The cleanup observations cover the tracked handles and payloads.

## Replay

The four FFmpeg-linked client binaries came from the Git archive of `73f88470bd5d2c50b5ba9bceca22060922732b5d`. The independent checker and its fixture helpers came from `e701f5f5aabce3e79fabf2840cead7e2f3803e90`. The build used the archived `nativeC` from `a1b0682235cc38ab818062cecc247e7ddc0b7e1c`. The FFmpeg libraries came from the twelve-callback built-in suite at `e0ef85cc40af98180965efd6a411c82dcdf320e7`, based on FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Library build receipt](../combined/twelve/builtin-macos-build.json)

These commands use paths relative to the repository root. The production clients exclude diagnostic hooks. The `diagnostic` and `sanitized` clients enable them.

```sh
revision=73f88470bd5d2c50b5ba9bceca22060922732b5d
archive=.research-cache/ffmpeg/releases/$revision
suite=.research-cache/ffmpeg/vive-media-twelve-builtin
check=.research-cache/ffmpeg/transcode-qa-fixtures/checker-e701f5f/ports/ffmpeg/transcode/check.py
results=ports/ffmpeg/results/transcode

python3 "$check" --ffmpeg-build "$suite/vive" --stock-build "$suite/stock" \
    --public "$archive/hybrid/vive-ffmpeg" --diagnostic "$archive/diagnostic/vive-ffmpeg" \
    --source-revision "$revision" --report "$results/macos-arm64.json"
python3 "$check" --ffmpeg-build "$suite/vive" --stock-build "$suite/stock" \
    --public "$archive/sanitized-public/vive-ffmpeg" --diagnostic "$archive/sanitized/vive-ffmpeg" \
    --source-revision "$revision" --sanitize --report "$results/macos-arm64-sanitized.json"
```
