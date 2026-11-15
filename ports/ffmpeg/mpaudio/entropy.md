# Layer III entropy and gapless presentation

The first registered checkpoint is retained at `78bab5fb`. The next source modules read MPEG-1 SCFSI, low-sampling-frequency scalefactors and Layer III Huffman codes. The prefix function returns the natural two-nibble magnitude symbol or four-bit count1 mask.

The separate pair and quad functions consume every escape and sign bit and return signed quantized frequencies. They take a physical byte view and an independent logical bit limit. An incomplete code, linbit field or sign refuses without advancing the cursor or publishing a result. The signed primitive and the registered prefix-only measurements are distinct. [Registered decoder](registered.md) · [Huffman results](results/huffman.json) · [Scalefactor results](results/scalefactors.json)

For the direct oracle we compiled the pinned decoder's own `get_vlc2` tables, initialized them through `ff_mpegaudiodec_common_init_static`, and compared the actual symbols, signed components and final bit positions. The 155,026 records include every codebook and symbol, both sign choices, high/zero linbits, non-byte-aligned starts, clipped physical buffers and clipped logical ends. The ordinary and ASan/UBSan builds agree. `huffman_tablegen.py` builds `huffman_tables.vive` from the original codebook lengths/symbols and quad tables. The ordinary bounded bit reader selects the path through that data.

```sh
python3 ports/ffmpeg/mpaudio/huffman_check.py --native "$NATIVE_C" \
  --ffmpeg-source "$BUILDS/src-stock" --ffmpeg-build "$BUILDS/stock" --out "$WORK/huffman"
python3 ports/ffmpeg/mpaudio/huffman_check.py --native "$NATIVE_C" \
  --ffmpeg-source "$BUILDS/src-stock" --ffmpeg-build "$BUILDS/stock" --out "$WORK/huffman-asan" --sanitize
```

`metadata.vive` parses Xing, Info, the LAME/Lavf/Lavc encoder-delay fields and VBRI. It computes the first visible sample, final discard boundary and the raw MPEG clock in units of 1/14,112,000 second. The presentation check compares 15 authentic sources read both from disk and from a nonseekable pipe. It verifies stream start, known Xing duration, each demuxed packet’s offset/timestamp/skip metadata and every decoded frame’s presented timestamp and sample count. A file with a size-bearing Xing tag can trim both ends. In the pinned raw demuxer a pipe retains its leading delay but loses the known frame count and trailing discard. A concatenated file whose measured length exceeds the tag size by more than one-sixteenth uses that same frame-count policy. [Presentation results](results/presentation.json)

```sh
python3 ports/ffmpeg/mpaudio/metadata_check.py --native "$NATIVE_C" --out "$WORK/presentation" \
  --samples "$SAMPLES" --ffprobe "$BUILDS/stock/ffprobe"
```
