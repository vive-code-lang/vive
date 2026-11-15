# Signed coefficients from the pinned Layer III decoder

The stock FFmpeg 8.1.1 fixed decoder produced 3,682 granule records from the 15 FATE and LAME inputs.

Each record contains the 576 signed integer coefficients before dequantization, the original packet’s physical byte position and size, the granule and channel indexes, its declared `part2_3_length` and its consumed scalefactor bits. The reader records stock’s actual zeros when missing reservoir data conceals a granule or when the count1 loop rewinds. [Receipt and three complete sample records](registered-quantized-results.json)

The observer clones the active FFmpeg bit reader before each pair or quad. It uses FFmpeg’s original VLC tables, reads linbits and signs, and checks its final bit cursor against the actual decoder’s cursor. The published coefficient array uses that stock result independently. The test builds one observer without any Vive code and two observers that separately compare the checked signed pair/quad results. One of these also instruments the fixed decoder, readers and public client with ASan and UBSan. All observers produced identical JSONL, public AVPacket/AVFrame traces and PCM. The unmodified release produced the same public traces and PCM.

The 15 real inputs had 330,098 pair and 113,819 quad symbols within the physical bitreader, with 53,280 nonzero coefficients of magnitude 15 or larger. The largest magnitude was 8,196. One granule in `extra_overread.mp3` was concealed. Changing the first LAME packet’s 613-bit declaration to 614 triggered two actual count1 rewinds at byte offset 417. The first- and sixth-stage registered decoder receipts remain independent of this signed-component observer. [Registered decoder checkpoints](registered.md)

Generate the full per-granule JSONL after the registered builds and corpus are available. The default output directory is `.research-cache/ffmpeg/mpaudio-registered/quantized/`.

```sh
python3 ports/ffmpeg/mpaudio/registered_quantized.py --sanitize \
  --native-c /path/to/nativeC \
  --report ports/ffmpeg/mpaudio/registered-quantized-results.json
```
