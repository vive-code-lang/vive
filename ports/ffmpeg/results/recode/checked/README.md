# Checked MPEG-4 recode oracle

On Apple M5 Max and Linux x86-64, the public, diagnostic and both client-sanitized builds from Vive `a096baad8cf1b459545ac04a481d6772cadd0fe6` each matched same-host stock FFmpeg 8.1.1 on twelve cases and 90 displayed pictures. Each host regenerated its inputs, direct stock reference streams and packet traces. Both ran the checker from the immutable application source, used nativeC `07ba3363cd5da14675a82a273c0977d19c17fa09` and compiled the client against the runtime from the application revision. [Mac release observations](macos-arm64.json) · [Linux release observations](linux-x86_64.json) · [Checked application revision](https://github.com/vive-code-lang/vive/tree/a096baad8cf1b459545ac04a481d6772cadd0fe6)

| Per profile or diagnostic trace | macOS arm64 | Linux x86-64 |
| --- | ---: | ---: |
| Compared compressed packet bytes | 10,110 | 10,099 |
| Compared displayed Y/U/V bytes | 829,440 | 829,440 |
| Decoder sends refused pending output | 76 | 76 |
| Pending packets later accepted after an encoder refusal | 25 | 25 |
| Zero-cap Matroska size / ffprobe exit | 610 bytes / 1 | 610 bytes / 1 |

All 11 stream/extradata records, all 90 ordered encoder/parser/pre-mux clock and packet flag records, all displayed timestamps and picture types, and all custody observations agree across hosts. The independently generated native media varies across hosts. Of the 90 packet records, 40 CRCs and 15 lengths differ. All 90 displayed-picture CRCs differ. Total packet bytes differ in five cases. Natural-4 and cap-4 yielded 471 bytes on Mac and 472 on Linux. Natural-29 and cap-32 yielded 3,117 and 3,113, respectively, and cap-12 yielded 1,192 and 1,187. The live positive checks compared every byte against that host’s stock output. [Independent native/scalar and fixed-input controls](../stock/cross-host.json)

The natural 29-picture case saw 22 encoder refusals while a decoder packet was pending. Eleven pending packets subsequently reached the decoder with the same shell, data pointer, buffer, timestamps and size. Each host’s ordinary and sanitized diagnostics returned the same complete custody record. A separately generated two-profile gated preview on the M5 produced the same normalized case and media records as the four release builds.

Mac used the freshly built media libraries with the image-demux close fix. Linux linked the retained twelve-callback hybrid with its image demuxer object rebuilt from `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. The FFmpeg libraries retained their ordinary compilation flags. The initial Linux subprocess observer failed on a stock version probe before any app case. The corrected observer recorded 315 subprocess observations in the successful run. [Image demuxer fix](https://github.com/vive-code-lang/vive/commit/ebfb94e4ede324d0a9fa570ef467f38efadcd393)

The runner generates progressive, limited-range 96×64 YUV420P MPEG-4 inputs in Matroska. Their cadence is 24000/1001, their sample aspect ratio is 4:3, and B pictures force decoder and encoder delays. It uses the supplied host’s stock FFmpeg and ffprobe to create both the input streams and the direct recode references. [Standalone runner](../../../recode/check.py) · [Stock source fixture and direct/raw control](../stock/README.md)

Five cases run to EOF after 1, 2, 3, 4 or 29 input pictures. Seven use the 29-picture input with caps of 0, 1, 2, 3, 4, 12 or 32. For each executable, the suite compares 90 pictures across twelve cases. The zero-picture case checks both the successful command exit and the subsequent ffprobe rejection of the same-size empty Matroska file.

Each run checks stream properties and extradata, ordered compressed payloads and packet fields under normal parsing and `+nofillin`, displayed PTS and picture types, and every decoded Y/U/V byte. Diagnostic runs also compare encoder input times and time bases, native encoder packet PTS/DTS/duration/size and the corresponding pre-mux records with the stock debug trace. Stock and Vive can drain at different points while emitting the same packets. Flush-phase observations are recorded separately from the timestamp comparison.

The diagnostic captures the real decoded AVFrame pointer, each plane’s data pointer and its underlying AVBuffer. Every encoder send and retry must use the exact pointers observed at decode. If a decoder send receives EAGAIN, the original packet shell, data pointer, buffer, PTS, DTS and size must survive until the next send. The long run additionally requires a successful retry of that packet after an encoder refusal. All seven native handles must be released exactly once, including the two separate packet shells, and each output must write one trailer. The normalized report omits process-local addresses. It retains media CRC32s for inspection. The live comparison uses complete bytes.

## Replay

From the repository root, set `stock` to the same-host FFmpeg 8.1.1 directory containing `ffmpeg` and `ffprobe`, and `apps` to the directory containing the four checked builds. Set `revision` to the Git revision used to compile those clients.

```sh
python3 ports/ffmpeg/recode/check.py \
    --stock-build "$stock" \
    --public "$apps/public/vive-ffmpeg" --diagnostic "$apps/diagnostic/vive-ffmpeg" \
    --public-sanitized "$apps/public-sanitized/vive-ffmpeg" \
    --diagnostic-sanitized "$apps/diagnostic-sanitized/vive-ffmpeg" \
    --source-revision "$revision" --report "$PWD/checked-recode.json"
```

Omit both sanitizer flags to run just the ordinary builds. Pass `--work DIR` to keep generated input files, stock references, checked outputs and raw diagnostic traces for inspection. The default uses a temporary directory. Stock’s cross-host control explains why an encoder on another architecture may produce different packet bytes. [Independent same-host comparisons](../stock/cross-host.json)
