# Filtered MPEG-4 recode on macOS arm64

Each of four Mac builds of `9e5bd7eff6890479ecba83b62c3e1c100e28e1a7` passed the 12 natural and capped cases with `-vf hflip` and with the default command. The compiler was `07ba3363cd5da14675a82a273c0977d19c17fa09`. The runs used the paired macOS FFmpeg 8.1.1 builds from stock `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Vive-backed `0316e1041591dc4266f245edd2f4c2fdbb62d839` with image2 close repair `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. The sanitized profiles instrumented the client and host adapter. [Paired library build](../../../../io/image2/macos-build.json)

| Command | Cases per build | Displayed pictures | Compressed packet bytes | Decoded YUV bytes |
| --- | ---: | ---: | ---: | ---: |
| Filtered | 12 | 90 | 10,143 | 829,440 |
| Default | 12 | 90 | 10,110 | 829,440 |

The coordinate control reflected each decoded Y, U and V plane independently and matched the registered stock filter before encoding. An independent encoder consumed those manual buffers at the original cadence, sample aspect, range and chroma location. The four clients then matched the encoded stock payloads and stream fields, packets with and without FFprobe timestamp filling, displayed picture types and times, and every decoded sample. The default command also matched the archived unfiltered `c2be66d` client’s stock controls. Each zero-cap command completed without a checked demux read. The 610-byte seekable empty Matroska matched stock’s size and FFprobe exit status. [Independent media observations](media.json)

Both diagnostic profiles followed the decoded AVFrame shell through the queue. Filtering detached all three plane addresses and their AVBuffer identities, then each encoder retry used those same new planes. Both diagnostics observed 90 completed transformations, 60 encoder retries and 76 decoder packet retries. The uncapped 29-picture decoder delivered its final source picture at PTS 1168 after flush. The command without the filter preserved the original decoder planes. [Command and retained-frame observations](custody.json)

The checked-in native probe cloned real decoder frames and compared their held bytes to stock’s original decoded video. Limiting libavutil allocations to 2,048 bytes on picture four caused its new destination backing to fail. The source planes and their references survived unchanged. Both the ordinary and sanitized probes then produced 25 more pictures on the same decoder, including one delayed picture, and checked all pixels of a separately allocated 97×65 YUV420P frame with three negative strides. [Retained-frame probe](../../../../../recode/hflip_frame_check.c)

A hard eighth read left seven complete filtered pictures matching stock. Refusing the third mux write preserved the first two stock packets, including their 255 compressed bytes and packet clocks. Cancelling a full queue released the queued picture and refused the producer’s next offer. All four clients refused an input/output alias and preserved the source file. The hook profiles released every tracked handle on each failure and published no result counters. [Failure observations](faults.json)

For a fresh run, set `SRC` to the filtered revision’s `ports/ffmpeg` tree, `BIN` to the directory containing the four profile builds, and `BASELINE` to the unfiltered `c2be66d` public executable. `STOCK` and `HYBRID` are the paired FFmpeg build directories. The second command compiles the exact native probe with each diagnostic profile’s checked objects. A subsequent review tightened the alias and third-write checks and replayed them against the original traces. [Five original top-level launches and exits](runtime-launches.json) · [Later refusal checks](refusal-replay.md) · [Build provenance](builds.md)

```sh
python3 ports/ffmpeg/results/recode/hflip/9e5bd7e/macos/check.py \
  --helpers "$SRC" --stock-build "$STOCK" --baseline "$BASELINE" \
  --public "$BIN/public/vive-ffmpeg" --diagnostic "$BIN/diagnostic/vive-ffmpeg" \
  --public-sanitized "$BIN/public-sanitized/vive-ffmpeg" \
  --diagnostic-sanitized "$BIN/diagnostic-sanitized/vive-ffmpeg" \
  --source-revision 9e5bd7eff6890479ecba83b62c3e1c100e28e1a7 \
  --compiler-revision 07ba3363cd5da14675a82a273c0977d19c17fa09 \
  --work "$WORK/independent" --report "$WORK/media.json"

python3 "$SRC/recode/hflip_check.py" --stock-build "$STOCK" --ffmpeg-build "$HYBRID" \
  --corpus "$WORK/independent/stock" --public "$BIN/public/vive-ffmpeg" \
  --diagnostic "$BIN/diagnostic/vive-ffmpeg" --public-sanitized "$BIN/public-sanitized/vive-ffmpeg" \
  --diagnostic-sanitized "$BIN/diagnostic-sanitized/vive-ffmpeg" --work "$WORK/owner-probe"
```
