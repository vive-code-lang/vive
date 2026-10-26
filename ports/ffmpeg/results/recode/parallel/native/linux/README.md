# Linux output replacement after open

A Linux x86-64 witness interposed on the first writable open of a prepared output. The parent kept a descriptor to its original inode. With the name unchanged, the inode retained one link. In the other two schedules the witness replaced the name with a hard link to the input or with another writer's file. The original output inode then had zero links, but the observer could still read every byte written to it. The input file and each named replacement kept their original contents. The separate macOS witness retargets the input symlink after the input open. [Normalized results](../linux-x86_64.json) · [Checker](check.py) · [Open interposer](after_output_open.c)

| Linux outcome | Commands | Observed result |
| --- | ---: | --- |
| Successful recode | 12 | Original descriptor contained 3,987 bytes. All 29 encoded packets, displayed pictures and 267,264 decoded YUV bytes matched same-host stock. |
| Injected third mux write failure | 6 | Two writes succeeded, the third failed, and 918 bytes remained on the original descriptor. |
| Cancellation while the picture queue was full | 6 | The unconsumed first picture was dropped, the second offer refused, and 610 bytes remained on the original descriptor. |
| Unsupported 90-degree rotation | 4 | The command exited 1 without opening the pre-existing output for writing. |

All 18 traced physical-output cases paired nine acquisitions with nine releases and joined the decoder worker. The four rotation controls did not enable handle tracing. The JSON records a null for an unobserved quantity. Queue-full counts reflect the particular thread schedules in these journals. The original Linux checker ran the commands. This packet was normalized from its reports, per-process logs and saved file observations without rerunning the media. [Normalized rows](../linux-x86_64.json)

## Library provenance

The application was `c2be66d` with Core compiler `07ba336`. The release mapping covered 23 application source files and 44 rendered C units per profile. The retained Linux FFmpeg 8.1.1 hybrid was originally built at `3a706b6` with callback compiler `4f00885`, then repaired by replacing `libavformat.a`'s `img2dec.o`. Its recorded Clang version was 18. [Original Linux hybrid receipt](../../../../encode/scheduler/linux/hybrid-build.json) · [Image cleanup](../../../../io/image2/README.md)

An independent comparison matched 35 callback modules and patches, 40 supporting files and 197 compiler/runtime inputs against snapshot `0316e104`. It regenerated the 32 C callback units linked by the twelve Vive archives. All matched the retained Linux C. Applying the `ebfb94e4` patch to FFmpeg's pinned source reproduced the repaired image-demuxer source. Of 2,314 object members in seven original/repaired FFmpeg archives, only `libavformat.a`'s `img2dec.o` differed. All four retained C and assembly configuration files matched. The application used the existing repaired libraries. The JSON lists the full revisions and per-archive member counts. [Mapping](../linux-x86_64.json)

## Replay

Use a Linux workspace, the four `c2be66d` application profiles, and a same-host stock FFmpeg 8.1.1 build. The following commands recreate the stock input and reference with the existing corpus generator. The published rotated control is the exact 874-byte fixture used in the Linux run. The checker saves per-process arguments, logs and retained-file observations under the work directory. Its detailed output includes machine paths and native addresses. The checked-in JSON keeps only portable observations.

```sh
port=ports/ffmpeg
native=$port/results/recode/parallel/native
mkdir -p "$RECODE_WORK"/{fixtures,ordinary,sanitized}
python3 "$port/recode/stock_check.py" --stock-build "$FFMPEG_STOCK_BUILD" \
  --work "$RECODE_WORK/fixtures"
tar -xOf "$port/results/recode/native/macos-evidence.tar.gz" \
  a096baa-native-evidence/fixtures/rotated.mkv > "$RECODE_WORK/fixtures/rotated.mkv"
cc -shared -fPIC -O2 "$native/linux/after_output_open.c" -ldl \
  -o "$RECODE_WORK/after_output.so"

for mode in ordinary sanitized; do
  suffix=
  if [ "$mode" = sanitized ]; then suffix=-sanitized; fi
  ASAN_OPTIONS=detect_leaks=1:abort_on_error=1 UBSAN_OPTIONS=halt_on_error=1 \
    python3 "$native/linux/check.py" --stock "$FFMPEG_STOCK_BUILD" \
      --public "$VIVE_PARALLEL_BUILDS/public$suffix/vive-ffmpeg" \
      --diagnostic "$VIVE_PARALLEL_BUILDS/diagnostic$suffix/vive-ffmpeg" \
      --preload "$RECODE_WORK/after_output.so" \
      --source "$RECODE_WORK/fixtures/source-29.mkv" \
      --reference "$RECODE_WORK/fixtures/natural-29-direct.mkv" \
      --rotated "$RECODE_WORK/fixtures/rotated.mkv" \
      --work "$RECODE_WORK/$mode" --report "$RECODE_WORK/$mode.json"
done
```
