# Matroska packet-copy baseline

The command, independent oracle, retained H.264 input and Core compiler came from the Git archive of `d08ce8e508cfd9a633b548417531835abe648a08`. The command linked the macOS arm64 FFmpeg library suite from Vive `3859745a7f5d4e7df23629f502516a61c447a75a`. The comparison tools came from that suite’s unmodified stock sibling. Both use FFmpeg n8.1.1, `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The run used Darwin 25.6.0 arm64 and Apple Clang 21.0.0. [Library build record](../../combined/windows/builtin-macos-build.json) · [FFmpeg release](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

Each run compared stock, the public command and its diagnostic build on 14 accepted policies. Eleven file and stream cases produced 238 packets. Two mid-GOP policies produced 13 and 15 packets. The H.264 clock case produced 48. The checker compared each packet’s bytes, track order, presentation and decode timestamps, duration and flags. It also decoded the selected media. PNG pixels, PCM samples and the MPEG-4 fixture’s display-order YUV planes came from independently generated arrays. For H.264, stock decoded the original elementary stream to 4,423,680 YUV bytes. Segment and track UIDs, container tags, offsets, indexes and whole-file byte identity are outside this comparison. [Ordinary observations](ordinary.json) · [Sanitized observations](sanitized.json)

| Observation | Stock n8.1.1 | Vive baseline |
| --- | --- | --- |
| First reordered MPEG-4 packet, milliseconds | Submits DTS −42 and duration 42. The Matroska block has no DTS and ordinary demux reports DTS −41, duration 41. | Same input to the muxer and same two demux projections. |
| Clocked H.264 packets 0 and 1 | Demux returns PTS 0 and 125 with absent DTS. The CLI submits DTS −83 and −42. | Submits both DTS values as absent. All 48 published payloads, timestamps, durations and decoded frames match stock. |
| Negative PNG sequence | Submits an initial PTS of −246 ms. Matroska’s default timestamp policy places the first output packet at zero. | Same per-packet timestamps before and after muxing. A separate input starting at +1250 ms retains its positive offset. |
| Stream starts with two B pictures | Default copying skips those two packets. `-copyinkf` keeps them. Both outputs decode the same 11-picture suffix. | Matches all submitted packets and both decoded suffixes. |
| Raw H.264 lacking both PTS and DTS | Matroska refuses the first packet after the header. | The diagnostic observes both missing timestamps before the native write. The failed write consumes the reference and cleanup releases the empty packet, output and input. |

Both runs also checked six real refusals, including a closed output reader and the untimestamped H.264 input. The diagnostic exercised 17 injected failures and one recovering EAGAIN read. The write fault passes an invalid stream index into the real interleaved muxer. The I/O faults reach the real AVIO writer callback. On the mid-write I/O fault the diagnostic observed a negative trailer status as well. Accepted prefix packets were compared against the original payloads after recoverable partial writes. Native event traces count acquired and released handles and inspect the physical packet shell after consuming operations.

The ordinary and sanitized JSON files are the independent outputs of the archived checker and compare byte-for-byte. Its short terminal summary counts the 11 general cases. The two first-key policies and the H.264 stream are recorded under `leading_nonkey` and `missing_dts`. Both sanitized executables import nine ASan memory-access reporters and nine UBSan handlers, including `___asan_report_load8` and `___ubsan_handle_type_mismatch_v1_abort`, and link `libclang_rt.asan_osx_dynamic.dylib`. Neither ordinary executable imports those reporters. Both sanitized runs used halt-on-error and produced no sanitizer log. Instrumentation covers the generated program and command adapters. The linked FFmpeg libraries are the existing release build.

## Replay

Materialize the command revision under `$archive`, build its `core/.lake/build/bin/nativeC`, and set `$suite` to a build of the pinned FFmpeg library revision. The suite contains `stock/` and `vive/`. From the repository root, the following commands run the ordinary pair and write its JSON. For the sanitized pair, add `--sanitize` to each build, use distinct output directories, and point the checker at those two executables.

```sh
python3 "$archive/ports/ffmpeg/build.py" --native-c "$archive/core/.lake/build/bin/nativeC" \
  --ffmpeg-build "$suite/vive" --out "$archive/public"
python3 "$archive/ports/ffmpeg/build.py" --native-c "$archive/core/.lake/build/bin/nativeC" \
  --ffmpeg-build "$suite/vive" --remux-test-hooks --out "$archive/diagnostic"
python3 "$archive/ports/ffmpeg/remux/check.py" --stock "$suite/stock" \
  --app "$archive/public/vive-ffmpeg" --diagnostic "$archive/diagnostic/vive-ffmpeg" \
  --report ordinary.json
```
