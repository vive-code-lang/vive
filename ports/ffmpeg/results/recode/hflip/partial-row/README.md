# A refused row after partial output

The filter writes into fresh planes so a failed row must leave the entire original picture intact. This probe supplies a short output span to the second U row of the first decoded picture. The actual checked row refused that span after the filter had completed 64 luma rows and one chroma row. Its output word retained its sentinel. The native filter returned `EINVAL`, and a held decoder reference still had the original data addresses, backing buffers and pixels. The filter could retry the same frame and continue decoding through EOF. The ordinary diagnostic and ASan/UBSan clients both passed. [Mac observations](../9e5bd7e/macos/partial-row.json)

The probe links the released host unchanged. It rebuilds the emitted `hflip_row.c` under a second symbol so the wrapper can shorten one span and call the same checked code. The existing decoded-picture fixture compares the retained planes with independent stock pixels. Its separate allocation refusal occurs on the fourth picture and leaves 25 more pictures to decode. [Injected row and replay](check.c) · [Release fixture](../../../../recode/hflip_frame_check.c)

With the two diagnostic builds from `9e5bd7e`, use the 29-picture compressed source and its independently decoded YUV file from the filtered media check.

```sh
python3 ports/ffmpeg/results/recode/hflip/partial-row/check.py \
  --diagnostic "$BIN/diagnostic/vive-ffmpeg" --diagnostic-sanitized "$BIN/diagnostic-sanitized/vive-ffmpeg" \
  --ffmpeg-build "$HYBRID" --host-source "$APP/ports/ffmpeg" \
  --source "$CORPUS/source-29.mkv" --pixels "$FILTERED_WORK/original-29.yuv"
```
