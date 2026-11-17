# HEVC access-unit parser

The HEVC parser finds picture boundaries across arbitrary input chunks, identifies the first independent slice and publishes dimensions, rate, picture type, structure and picture order. The same picture-order calculation is registered in the HEVC software decoder. On malformed slice metadata the parser preserves the packet and the fields it has already read. [Frame boundaries and picture order](framing.vive) · [Parser and slice syntax](parser.vive)

The adapter borrows the NAL bitstream once per slice. Surface reads fixed-width fields and unsigned Exp-Golomb values and returns the cursor even when a slice is refused. FFmpeg supplies packet assembly, parameter-set and SEI services, logging, storage and the public structures. [Shared bit reader](../golomb.vive) · [ABI adapter](hevc_parser_adapter.h)

Build both tools from the pinned FFmpeg archive, then compare with a raw HEVC sample from the upstream FATE corpus.

```sh
P=ports/ffmpeg/h26x/hevc_parser
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive" "$SAMPLES/hevc/pir.hevc"
make -C "$OUT/vive" fate-hevc SAMPLES="$SAMPLES"
```

The public comparison checks fragmented input, complete frames, damaged syntax, decoder output, repeated EOF and signed picture-order transitions. [Packet and FATE reproducer](check.py)
