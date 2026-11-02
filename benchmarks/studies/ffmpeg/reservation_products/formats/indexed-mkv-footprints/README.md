# Full Linux indexed Matroska writer footprints

The original experiment measured the complete FFmpeg 8.1.1 command, the two-worker recoder with FFmpeg’s Matroska writer, and the same recoder with its checked indexed writer. The application used source and runtime headers from `304904961` and the `e293808d` Core issuer. Both recoders linked against the full image2-fixed media SDK with twelve checked callbacks. The historical control relinks the checked command after removing fourteen mux objects, the adapter translation unit and `VIVE_MKV_MUX`. The original reducer takes each unstripped executable’s file length and the GNU `size -A` value for its `.text` section.

| Complete Linux command | File bytes | .text bytes |
|---|---:|---:|
| Stock FFmpeg | 26,648,840 | 19,647,381 |
| Matched C writer | 21,262,752 | 14,852,186 |
| Checked indexed writer | 21,310,896 | 14,893,386 |

The October executables and the November source builds produced all six values. The checked writer adds 48,144 file bytes and 41,200 text bytes relative to the matched C writer. All 158 application command argument lists match after normalizing compiler and build-directory paths. Complete ELF contents differ, including 83,325 `.text` bytes in stock, 65,426 in the C writer and 65,264 in the checked writer. The report identifies every changed ELF section. [Physical measurements and complete output comparisons](qualification.json)

```sh
./benchmarks/bench study ffmpeg-indexed-mkv-full-footprints --history
./benchmarks/bench study ffmpeg-indexed-mkv-full-footprints --stage-only --cache /tmp/indexed-full
./benchmarks/bench study ffmpeg-indexed-mkv-full-footprints --cache /tmp/indexed-full --cc clang-18 --jobs 4
```

A cold Linux build uses Lean 4.19, Ubuntu Clang 18, NASM and the FFmpeg 8.1.1 build dependencies. Source preparation restores both original Core issuers, the exact application and grader imports, and the recorded full FFmpeg configurations. Supply the pinned FFmpeg archive with `--archive`. Supply completed media builds with `--stock-sdk` and `--hybrid-sdk`, or inspect an existing application pair under `--products` with `control/vive-ffmpeg` and `vive/vive-ffmpeg`. Use `--out` to retain a compact report. [Direct application inputs from the original link journal](application-roots.json) · [Full media SDK reconstruction](../../audio/av-recoder-footprints/README.md)

The default grades the original 48,969-byte input captured from the synthetic nine-picture MPEG-4 and 18,000-sample PCM fixture. Each executable writes it to a file and to stdout. All six fresh outputs matched the historical lengths, all 14 packet clocks and payloads, nine decoded frames, 36,000 PCM bytes and 375 duration ticks. The checked file resolved four SeekHead entries and both keyframe seeks. Comparing every wire byte against the October outputs isolated differences to Matroska identifiers and their CRCs. The original binaries produced the same pattern when run again.

The size reducer also regrades the 432 recorded timing observations and 18 warmups against the six archived command cells. These clocks come from the October three-input, two-transport schedule. The bounded command timing selector `ffmpeg-command-indexed-mkv` has its own restricted SDK and sample boundaries. [Original command source and study](https://github.com/vive-code-lang/vive/tree/46e7f1c018e7021d0f1e0019b6db8d8b330768a9/ports/ffmpeg/mkv_mux/bench) · [Bounded indexed command](../../../packet_products/README.md)

The linker attributes the 41,200 additional text bytes to 36,413 bytes in the fourteen checked writer objects, 4,758 in the adapter, 109 in alignment and an 80-byte reduction in host dispatch. The native Matroska encoder contributes 32,990 bytes in each image. Issue #261 tracks the cost of these checked exports against the matched C writer. [Linked contributions](linked-contributions.json) · [Issue #261](https://github.com/vive-code-lang/vive/issues/261)

