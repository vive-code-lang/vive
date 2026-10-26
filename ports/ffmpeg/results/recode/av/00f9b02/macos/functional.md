# Selecting duration for a streaming Matroska header

`00f9b0215ad8bffc90def27bb54fe9c3012fb82f` copies the global and two selected streams’ `DURATION` tags while the decoder still owns the input. FFmpeg copies the strings to output-owned metadata. Its Matroska writer chooses the duration and rounds it to milliseconds. This change adds 11 production C lines (172 net `o200k_base` tokens) and changes no Vive source. Each of four profiles emitted the same 44 checked C units as `b9d23b1`. [Production change](https://github.com/vive-code-lang/vive/commit/00f9b0215ad8bffc90def27bb54fe9c3012fb82f) · [Recorded outputs](qualification.json)

| Input | Duration on stdout (ms) | Duration after the seekable trailer (ms) |
|---|---:|---:|
| Audio ends first | 1,209 | 1,210 |
| Video ends first | 419 | 418 |
| Audio starts 73 ms late | 500 | 501 |
| Positive global hint, 222.6 ms | 223 | 418 |
| Invalid global hint | 418 | 418 |
| Zero global hint | 418 | 418 |
| A longer audio stream is unselected | 418 | 418 |
| Untagged input on stdin | absent | 418 |

For each of the 16 outputs, the four candidate builds matched stock on the physical Segment Info field, reopened duration, packet payloads and clocks, displayed video and PCM. Both diagnostic clients also exercised a blocked queue and a third-write failure with known and unknown input duration. The same builds passed the three independent-clock media cases, wrong-writer and duplicate-write rejections, and earlier four-profile filtered and plain single-video regressions. The ASan/UBSan builds instrument the client and its generated code. The linked FFmpeg libraries are the existing paired build. [Original command records](command-records.tar.gz) · [Matched FFmpeg libraries](../../../../io/image2/macos-build.json)

A supplemental probe made one of the three duration-dictionary calls return `ENOMEM` on each run. All six runs across ordinary and sanitized diagnostic clients preserved a pre-existing destination byte for byte. They released all six handles acquired before the error and joined the decoder, with no header, packet or trailer written. The two uninjected controls wrote nine packets. The probe substituted only the dictionary call in the native adapter. Timing used the unmodified release. [Refusal results and probe](duration-alloc/)

On the larger benchmark fixtures the early durations were 375, 4,003 and 3,333 ms. Stock and Vive wrote the same physical field and file size for each captured stdout conversion. The medium seekable file recorded 4,004 ms, as stock did. Packet, pixel, audio and metadata checks ran before the separate timed processes. [Corrected benchmark and raw data](benchmark.md)

Build the exact app with `--parallel-recode` against the pinned Core compiler `07ba3363cd5da14675a82a273c0977d19c17fa09`. Add `--recode-test-hooks` for diagnostics and `--sanitize` for ASan/UBSan. After the stock media fixture has been created, reproduce the duration check with the pinned script. [Application and replay](../../../../../recode/av/README.md)

```sh
python3 ports/ffmpeg/recode/av/duration.py --stock-build "$STOCK" --app "$CLIENT" \
  --corpus "$STOCK_CORPUS" --work "$WORK/duration"
```

Use `--faults` with a diagnostic client to include the two forced failures for each of the known and unknown-duration inputs. The command archive preserves original argv, UTC, working directories and return codes, including the nonzero returns that each checker expected. Compiled binaries, large media and stderr remain in the private evidence packet.
