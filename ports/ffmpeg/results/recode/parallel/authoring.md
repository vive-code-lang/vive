# Two-worker recode source and file exits

The opt-in application is Vive `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3`. The serial baseline is `a096baad8cf1b459545ac04a481d6772cadd0fe6`. Both used Core `07ba3363cd5da14675a82a273c0977d19c17fa09` and the registered FFmpeg 8.1.1 build pinned to `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

## Authored source

| Source measured across both revisions | Net bytes | `o200k_base` | `cl100k_base` |
| --- | ---: | ---: | ---: |
| Checked worker and additions to its declaring modules | 13,610 | 3,423 | 3,418 |
| Native pthread, frame handoff, input/output and command adapters | 15,218 | 4,159 | 4,080 |
| Python build option and export grants | 591 | 138 | 136 |
| Four complete checked FFmpeg modules at the selected revision | 37,176 | 9,533 | 9,528 |

The first row counts 385 lines of new worker source and 70 added lines in `transcode/media.vive` and `encode/codec.vive`. The scheduling and cleanup code uses 2,163 / 2,159 tokens. The worker endpoint types and authority wrappers use 693 / 693. The imports and private gates in the two existing modules use 567 / 566. Each pair gives `o200k_base` first. The grants authorize only the three declaring modules for the closed worker exports. Pthread launch, wakeups and frame-pointer swaps still use the native host. [Per-file source costs](source-cost.json)

The last row counts the complete source of `recode/parallel.vive`, `recode/stages.vive`, `transcode/media.vive` and `encode/codec.vive` once each. It includes previously shipped wrappers for other profiles in both shared modules. The native row includes comments, the public header, diagnostic hooks, and the changes to shared host files. The counter excludes compiler and FFmpeg source, the standard storage library, generated C, test programs and reports. Source tokens describe authoring footprint.

The net is the complete after-file token count minus its before-file count. The raw report also counts contiguous added and removed chunks separately. For the checked files, every change adds lines. Independent chunk tokenization gives 3,425 / 3,420 added tokens, two more than the net in each encoding because token boundaries span adjacent lines. The native files added 4,253 / 4,172 and removed 94 / 92. The build wiring added 170 / 168 and removed 32 / 32.

Run from the repository root with Python 3.12 and tiktoken 0.13.0. The retained count records the full installed package version.

```sh
python3 ports/ffmpeg/results/recode/parallel/count.py \
  --before a096baad8cf1b459545ac04a481d6772cadd0fe6 \
  --after c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3 \
  --out /tmp/vive-parallel-source-cost.json
cmp /tmp/vive-parallel-source-cost.json ports/ffmpeg/results/recode/parallel/source-cost.json
```

## Unchanged serial exports

The frozen Core compiler emitted identical C bytes for the old `recode_mpeg4` (44,185 bytes), `transcode` (22,921) and `encode_mpeg4` (24,584) from both source trees. Each also matched the C in the preexisting serial binary build. Recompilation with Apple Clang 21.0.0 at `-O2` produced byte-identical objects for each entry. The released parallel decoder and encoder emitted exactly the 29,771 and 28,337 C bytes used to qualify the private workers. This comparison covers the checked exports. The native bridge and executable build wiring have the source changes in the table above. [Emission comparison](source.json)

The two-worker custody check admitted 139 typed procedures. It rejected seven programs that forged an authority, reused a moved picture or shell, or mishandled a decoder retry. Each worker export failed when any one of the three required native grants was omitted.

```sh
release_root=.research-cache/ffmpeg/releases
serial=a096baad8cf1b459545ac04a481d6772cadd0fe6
parallel=c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3
compiler=07ba3363cd5da14675a82a273c0977d19c17fa09
python3 "$release_root/$parallel/ports/ffmpeg/recode/parallel_custody_check.py" \
  --bin-dir "$release_root/$compiler/core/.lake/build/bin"
```

## Real file exits

The 20 cases compare the diagnostic serial and parallel binaries on macOS 26.7.1 arm64. The ordinary and ASan/UBSan runs produced the same rows. Each arm compared the original input's bytes, device, inode and hard-link count before and after the command. All 80 invocations preserved them. The fixture is a 29-picture 96×64 MPEG-4 Matroska file at 24000/1001 fps. Stock `ffmpeg` and `ffprobe` compare packet timelines with and without demuxer timestamp filling and payloads, displayed picture metadata and every decoded Y/U/V byte for readable results. Matroska track and segment identifiers vary across encodes.

| Observed exit | Serial and two-worker destination |
| --- | --- |
| Uncapped and past-EOF cap | 29 equal pictures and packets |
| Caps 0, 1 and 4 | Both cap-0 outputs are 610 bytes and rejected by ffprobe. The other caps produce 1 or 4 equal pictures |
| Same pathname, hard link and symlink | Both exit 1 and preserve the original input and alias contents |
| Invalid input, rejected input open or header | Preexisting 34-byte destination preserved |
| Read refusal on call 6 | Four equal displayed pictures remain |
| Decoder receive refusal on call 3 or mux write refusal on call 3 | Two equal displayed pictures remain |
| Encoder send refusal on call 5 | Same 610-byte output extent and probe refusal |
| Trailer, encoder close, output close or input close refusal | Exit 1 with all 29 equal pictures retained |
| First frame allocation refused | Both exit 1. Serial replaces the destination with 610 bytes. The parallel command preserves its original 34 bytes |

The last case hits different allocations. The parallel command allocates its queue spare before opening the output. The serial command's first frame allocation occurs after it has opened the output. Empty or incomplete files that `ffprobe` refuses are compared by extent and observed disposition. [Ordinary raw rows](file-exits-macos-arm64.json) · [Sanitized raw rows](file-exits-macos-arm64-sanitized.json)

The replayer generates the stock fixture by default. It can also accept an existing copy through `--fixture`. These commands use the same pinned diagnostic builds and reverse-builtin stock suite as the recorded runs.

```sh
stock=.research-cache/ffmpeg/vive-media-img2dec-close-builtin/stock
for profile in diagnostic diagnostic-sanitized; do
  python3 ports/ffmpeg/results/recode/parallel/file_exits.py \
    --stock-build "$stock" --profile "$profile" \
    --serial "$release_root/$serial/$profile/vive-ffmpeg" \
    --parallel "$release_root/$parallel/$profile/vive-ffmpeg" \
    --report "/tmp/vive-parallel-file-exits-$profile.json"
done
```
