# Encoder control with acquired input descriptors

On application `fc09155c15ee972453a04eae1f4735a66183d631`, the repaired C scheduler and checked Vive scheduler passed the same stock FFmpeg encoder oracle in ordinary and ASan/UBSan builds. The per-packet, decoded pixel, clock, failure and lifetime observations had zero differing fields. Each run compared 392 packets across 14 admitted cases, 20 input and limit cases, four corrupt-tail lookahead cases, four real I/O failures and 23 injected errors or retries. The complete normalized report also matched the earlier image-sequence release. The client sanitizers produced no findings. [Receipt](receipt.json) · [Raw encoder, alias and build reports](evidence.tar.gz) · [Earlier release](../selected.json)

The file-alias checker passed 150 cases on each of the eight executables. The input media included four authored Y4M frames, a stock MPEG-4/Matroska stream and numbered or literal PNGs. All 147 earlier cases retained their exact outcomes. The new sparse-sequence cases refused an output that would create a target behind a one-hop or two-hop dangling input symlink. An unrelated output stayed writable and matched stock QOI bytes. Every run accepted 40 outputs and refused 110. All eight reports were byte-identical. [Release alias checker](../../../io_alias_check.py)

## Build comparison

The application uses the `0316e1041591dc4266f245edd2f4c2fdbb62d839` Core compiler. Its C runtime headers come from the application archive. Their full Core trees differ. Both sides used the new built-in FFmpeg 8.1.1 library pair, pinned at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The hybrid includes the two-return image demuxer handle correction recorded at `ebfb94e4ede324d0a9fa570ef467f38efadcd393`. We compared its source and patch against the qualified input and verified that the stock image demuxer source matched the pristine upstream file. [Image demuxer evidence](../../../results/io/image2/README.md)

In each of the four build modes the checked and C pairs had identical compiler and linker command arguments, 41 identical unaffected generated C sources, 41 identical unaffected objects and one identical archive. Only the scheduler export was replaced. All 42 generated C files in each independently built checked client also matched the four corresponding producer builds. Both ordinary executables matched the producer byte for byte. The separately built sanitizer executables differed. Their objects record the distinct compilation paths, and the paired builder normalizes archive member dates. [Paired builder](../build_control.py) · [Full comparator and build records](evidence.tar.gz)

The whole repaired C source uses 1,010 tokens under both tokenizers. The checked scheduler uses 1,124 `o200k_base` and 1,126 `cl100k_base` tokens. Its resource types and native bindings add 2,296 and 2,299, respectively. The original C submission, failure and one grader-authored repair are retained in the earlier study. [Original authoring study](../README.md)

## Replay

Use the two frozen grader scripts and four-mode build recipe in the earlier study. For this run use the following application, compiler and library inputs. Keep the same C candidate, grader and encoder oracle revisions. The `build-vive.json` receipt lives under the new library pair. [Build and encoder grade commands](../README.md)

```sh
APP=fc09155c15ee972453a04eae1f4735a66183d631
COMP=0316e1041591dc4266f245edd2f4c2fdbb62d839
MEDIA="$PWD/.research-cache/ffmpeg/vive-media-img2dec-close-builtin"
NATIVE="$PWD/.research-cache/ffmpeg/releases/$COMP/core/.lake/build/bin/nativeC"
RECEIPT="$MEDIA/evidence/build-vive.json"
```

After the paired builds, the alias wrapper runs the archived checker against each public, diagnostic and sanitizer executable. It keeps the exact report and any sanitizer logs for every invocation and compares all rows against the checked public result.

```sh
python3 ports/ffmpeg/authoring/encode/acquired/check_aliases.py \
    --source-root "$R/app" --stock-build "$MEDIA/stock" --pairs "$R/pairs" --out "$R/aliases"
```
