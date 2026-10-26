# Buffered video encoder results

Vive submitted progressive YUV420P frames to the MPEG-4 encoder and wrote its packets to Matroska. All 392 packets in 14 accepted cases matched FFmpeg 8.1.1 in content, duration, flags and timestamps. The checks compared decoded frames in display order, including lossy textured clips and flat frames whose Y, U and V bytes were all recovered exactly. The six ordinary and sanitizer reports across the native range converter and its two checked successors were byte-identical. [Shared oracle output](macos-arm64.json) · [Build revisions, toolchain and executable sizes](releases.json)

| Observation | Result |
|---|---|
| 129 frames, including 85 B pictures | 126 real `EAGAIN` sends retried the same frame, backing address and PTS. Three packets arrived after the null flush. |
| Four-frame cap | The null send itself returned `EAGAIN` twice. After it succeeded, two packets remained to receive. |
| 24,000/1,001 fps | The first packet reached the muxer at PTS 0 ms, DTS −42 ms and duration 42 ms. A normal Matroska read reported DTS −41 ms and duration 41 ms. The checker compares each stage to its own stock control. |
| Five valid frames then an invalid marker | The default command finished all five frames. With `-xerror`, stock and Vive reported failure after writing the same five packets. A short final plane ended cleanly in both modes. |
| Live output | A real stdout pipe carried a complete 18,012-byte first packet while eight Y4M frames were withheld. After stdin closed, all 128 packets matched the reference. [Live receipt](live.json) |
| Resource ownership | Seven bad clients failed to type-check, including sending after flush, resending a consumed packet, discarding a pending retry, and closing before trailer. Only the module declaring the native operations could be granted permission to export them. [Compiler diagnostics](custody.json) |

The suite also covers 20 input or frame-limit cases, four deliberately capped corrupt tails, four I/O failures and 23 injected faults or retries. At a frame cap with `-xerror`, FFmpeg’s worker can read and report a later malformed packet. Vive stops requesting frames at the cap. Both produce the same requested pictures. The file-identity suite checked ordinary files, inherited descriptors, redirected stdout and numbered image input. [File cases at `0b7c703`](aliases.json) · [Earlier video, QOI and Matroska regressions](regressions.json)

The f89 Linux x86-64 replay of `3a706b6` ran the same command with both unmodified FFmpeg libraries and the hybrid libraries. All four ordinary and client-sanitized reports agreed on that host, including 392 accepted packets and all 23 injected cases. Each build also preserved input bytes on the earlier 120 file cases. Compressed sizes in four textured cohorts and the diagnostic trace of a closed pipe differed across operating systems. Each host matched its own pinned stock encoder. The Linux hybrid verified Vive imports in 13 FFmpeg objects. [Linux run summary](linux/summary.json) · [Linux oracle](linux/oracle.json) · [Linux library build](linux/hybrid-build.json)

The `0b7c703` public executable was 17,358,088 bytes. The public executable using libswscale at `54d3812` was 18,518,440 bytes. These are unstripped macOS arm64 link sizes. FFmpeg still supplies the MPEG-4 codec, demuxer framework and Matroska writer. The Core proof audit at compiler `427195f` checked 5,082 public theorem declarations against `propext`, `Quot.sound` and `Classical.choice`. The media comparisons exercise the compiled program and its native adapters. [Application source and build](../../../encode/) · [Checked range conversion](../range/)

## Input acquisition and image cleanup

At `fc09155c`, the commands retain the identity of the object FFmpeg opened. They compare it with the acquired writable descriptor before truncation. All 392 encoder packets still matched stock on both M5 and Xeon. The complete ordinary and sanitizer encoder reports on each host matched that host’s earlier raw report byte for byte. All four runs also produced the same 150 file-case observations, including refusal of new outputs that would give a dangling numbered input a target. [Release and compiler revisions](acquired/release.json) · [File cases](acquired/file-cases.json) · [Concurrent rename tests and limits](../../io/acquisition/) · [Image reader descriptor counts](../../io/image2/)

On M5 the two tested compilers emitted identical C and objects for all 42 application units. The repaired C scheduler and checked scheduler also matched on the packet, picture, clock and failure cases. Only the scheduler object differed in that timing comparison. During the first sanitizer campaign, the uninstrumented stock process timed out on a malformed Y4M marker. Three isolated stock repeats returned the expected error with five packets, and the full unchanged campaign then passed. [First attempt and replays](acquired/stock-timeout.json) · [Matched C comparison](../../../authoring/encode/acquired/) · [Whole-process timings](../bench.md)

## Reproduce

Use the pinned upstream built-in stock/hybrid library pair and a Core `nativeC` built from `427195f`. The optional client source is `0b7c703` and its encoder oracle is identical to `bf2113a`. Run these from a checkout with the paired libraries and the selected public and diagnostic binaries. Add `--sanitize` when building both binaries for the sanitizer replay. The diagnostic build uses `--encode-test-hooks`; add the transcode and remux test flags for their separate regression suites.

```sh
FF=.research-cache/ffmpeg/vive-media-reverse-builtin
APP=.research-cache/ffmpeg/releases/0b7c70311617878a987bd61dd192677b0ff06bc1
python3 ports/ffmpeg/encode/check.py --stock-build "$FF/stock" \
  --public "$APP/public/vive-ffmpeg" --diagnostic "$APP/diagnostic/vive-ffmpeg" --report /tmp/encode.json
python3 ports/ffmpeg/encode/live_check.py --stock-build "$FF/stock" --public "$APP/public/vive-ffmpeg"
python3 ports/ffmpeg/io_alias_check.py --stock-build "$FF/stock" --app "$APP/public/vive-ffmpeg"
```
