# VVC coding-tree decoder

Ten Surface providers cover the decisions in FFmpeg 8.1.1's `libavcodec/vvc/ctu.c`. With all ten enabled, preprocessing the 2,930-line source file leaves its mode enum and two forwarding functions. Its object imports 34 checked workers. The reference-row provider connects one more worker to the frame scheduler. [Provider list](vvc_ctu/providers.txt)

- The CTU driver initializes tile and quantization-group state, checks termination, and releases completed coding units. The partitioner interprets binary, ternary and quadtree splits and controls separate luma and chroma trees. [Driver](vvc_ctu_driver/driver.vive) · [Partitioner](vvc_ctu/partition.vive)
- Coding units select intra, inter, block-copy or palette prediction and record the maps consulted by later blocks. [Coding units](vvc_ctu_coding/coding.vive) · [Intra](vvc_ctu_intra/modes.vive) · [Inter](vvc_ctu_inter/driver.vive) · [Palette](vvc_palette/decode.vive)
- Transform parsing creates coefficient blocks, decodes coded-block and transform-skip flags, selects LFNST and MTS, and updates quantizers. [Transform syntax](vvc_ctu_transform/syntax.vive) · [Transform selection](vvc_ctu_intra/transforms.vive) · [Quantizers](vvc_ctu_quant/quant.vive)
- Filter syntax derives SAO offsets and ALF selections. Reference-row collection determines which rows of a reference picture must be ready. [SAO](vvc_ctu_filters/sao.vive) · [ALF](vvc_ctu_filters/alf.vive) · [Reference rows](vvc_reference_rows/collect.vive)

FFmpeg supplies its typed frames, pool handles and callback tables. The coding-tree parser calls the selected entropy decoder and feeds the prediction, inverse-transform and filtering stages.

## Reproduce the checks

Use the archive and sample tree from the [VVC build instructions](VVC_COVERAGE.md#reproduce-a-decoder-run). The `--cohort` file selects just the providers for this coding-tree comparison. Run from the repository root.

```sh
work=$(mktemp -d)
python3 ports/ffmpeg/h26x/qualify_vvc.py build "$work/build" \
  --archive "$ARCHIVE" \
  --cohort ports/ffmpeg/h26x/vvc_ctu/providers.txt \
  --samples "$SAMPLES"
python3 ports/ffmpeg/h26x/vvc_ctu/media_check.py \
  --stock "$work/build/native/ffmpeg" --checked "$work/build/checked/ffmpeg" \
  --samples "$SAMPLES" --out "$work/media"
```

## Recorded comparison

On M5, the native and Surface builds each passed all 32 configured VVC FATE targets. A ten-provider build and pristine FFmpeg agreed on 224 public decodes across 32 streams. The seven variants include the whole input, four truncations around the first coded slice, removal of the last byte, and a zeroed first-slice payload. All return statuses, 5,892 frame records and 5,820 diagnostic lines matched in each producer's order. Ordering between asynchronous log producers varied.

The ten-provider decoder matched all 498 published Y, Cb and Cr MD5 values for the 166 frames in ITU H.266.1 PALETTE A–E. A–D use 10-bit 4:4:4 and E uses 10-bit 4:2:0. On 155 frames a direct observer matched reference lists, motion vectors, histories and CABAC state before and after all 53,508 inter coding units.

The individual direct tests cover 220,000 split masks, 165,888 prediction decisions with exact CABAC consumption, 1,296 complete transform trees, 32,768 signed quantizer updates with 5,155 refusals, and 12,288 complete filter records with 82,274 consumed bins.
