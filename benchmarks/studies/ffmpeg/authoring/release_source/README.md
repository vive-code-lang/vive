# FFmpeg release source counts

The receiver recounts frozen Vive modules, upstream FFmpeg C functions, adapter and declaration files, original diff variants and regenerated SubRip C. It applies the counting method recorded for each subject, including complete files with comments, declarations through their closing delimiter, separately tokenized components and the original transcode lowering and transpose patches. The two named encodings are `o200k_base` and `cl100k_base`. The qualification used tiktoken 0.13.0. [Subjects, source extents and original values](inventory.json)

```sh
./benchmarks/bench study ffmpeg-authoring-release-source -- --tokenizer-env /path/to/venv --out /tmp/ffmpeg-release-source.json
```

Select an environment containing tiktoken with `--tokenizer-env` or `VIVE_BENCH_TOKEN_ENV`. Command help and `--evidence-only` use only the Python standard library.

An ordinary Vive checkout supplies the public Git objects. Each source entry records its original revision and path. A public witness is another reachable revision containing the same Git blob at that path. The study retains the original file bytes when public history has no matching blob. It also retains the uncommitted H.264 scalar control recovered from two identical copies in its original release cache. The snapshots preserve their source notices and license terms. FFmpeg inputs come from upstream commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The receiver uses the primary checkout’s cached FFmpeg source, accepts `--ffmpeg-source /path/to/FFmpeg`, or downloads the required files at that public commit.

The original index contains 644 values in 40 receipts. The receiver reproduces 611 indexed source measurements and 78 additional measurements recorded by the original experiments. They include all 20 source counts from the recovered disc PCM literal, forwarding and payload trials. Eight source values describe four proposed refusal spellings whose experimental bodies remain unavailable. The index also contains 22 compiled transcode object sizes and three decoded MP3 media extents. The [compiled export receiver](../../export_artifacts) measures the transcode objects. The MP3 media study compares complete decoded PCM. [Per-record qualification](qualification.json)

| Release measurement | Recounted scope |
|---|---|
| FFprobe scalar calls | All five before/after procedure extents, ten line counts and ten `o200k_base` counts. The AIFF packet procedure went from 155 to 131 tokens. |
| Raw and still MJPEG probes | All six line/token pairs. The checked raw file is 710 tokens and the shared marker file is 297. The still procedure fell from 640 to 513. The stock raw and still C functions are 502 and 594. |
| H.264 MP4-to-Annex-B | Both encodings on stock FFmpeg and each before/after wire file, filter, adapter, declaration, builder and patch, for 26 values. |
| AVUtil channel layouts | The two name modules are 234 lines and 1,931 tokens. The five upstream entries and wrappers are 842 tokens and the adapter is 299. The lifetime modules are 182 lines and 1,631 tokens. Six upstream C functions are 562 tokens and the storage bridge is 614. |
| WAVE INFO | The checked module went from 127 to 389 lines and the C adapter from 91 to 81. |
| SubRip muxer | The checked source is 173 lines and the C adapter 50. Regenerated header and packet C match the original 1,001 and 12,323 bytes. Their newly measured line counts are 29 and 296. |

The other release rows cover the rational, token, NAL, JPEG, MPEG-4, file-protocol, DAUD, LATM, PCM, recode, resample, Surface Paeth and transpose sources. Byte-identical public source matches, original source-host snapshots and reconstructed patch variants remain identifiable in the inventory. No model attempts or runtime clocks enter the count.

## Regenerate the SubRip exports

The standalone stage restores all 139 compiler and runtime inputs for e216a76f8 from the public d60d09cc5 PCM issuer plus the exact scoped Git difference. It also restores the 42975b20c mux module and its original PNM helper. Build with Lean 4.19.0 and invoke the historical `export-many` command.

```sh
SRT=benchmarks/studies/ffmpeg/authoring/release_source/srt
python3 "$SRT/stage.py" --repo . --output "$OUT"
(cd "$OUT/core" && lake build nativeC)
mkdir -p "$OUT/generated"
"$OUT/core/.lake/build/bin/nativeC" export-many "$OUT/ports/ffmpeg/srt/mux.vive" "$OUT/generated" \
  srt_header vive_srt_header srt_packet vive_srt_packet
cmp "$OUT/generated/vive_srt_header.c" "$SRT/vive_srt_header.c"
cmp "$OUT/generated/vive_srt_packet.c" "$SRT/vive_srt_packet.c"
```

The Linux build linked the original issuer, generated both C files and reproduced both archived byte counts. Independent public staging matched the worker’s complete compiler input tree and both Vive module files byte for byte. The default source study counts those retained C exports directly. [Issuer and generation receipt](srt/issuer.json)

The refusal-spelling table records seven before/after files. The three committed FLAC rewrites reproduce 23/104/83 added propagation sites, 4/12/7 removed blocks, and 341/1,292/1,067 saved UTF-8 bytes for the decoder, framing and subframe modules. Twenty of the 28 token cells can be recounted. Four proposed bodies survive only in the table, which records their remaining eight token cells and twelve edit/byte cells. [Original release and source extents](inventory.json) · [Recover the four proposed drafts in issue #268](https://github.com/vive-code-lang/vive/issues/268)
