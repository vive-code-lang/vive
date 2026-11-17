# NAL conversion for media containers

MOV, Matroska and other libavformat muxers turn Annex B video packets into length-prefixed NAL units. The Surface code finds start codes, builds or replays FFmpeg's reusable NAL list, reads MP4 lengths and removes emulation-prevention bytes from an RBSP. It preserves the format library's conventions for zero runs, a start code with no following NAL header, and padding of newly allocated RBSPs. The adapter owns AVIO and buffer allocation. [Surface implementation](nal.vive)

```sh
python3 ports/ffmpeg/avformat/format_nal/build.py stock --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/avformat/format_nal/build.py vive --archive "$ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/avformat/format_nal/check.py "$BUILD/stock" "$BUILD/vive" "$FATE"
```

On Apple arm64, the original and Surface helpers agreed across 4,200 padded inputs, their start offsets, MP4 length widths, RBSP header widths, memory allocation refusals and list replays. Fragmented MP4 outputs matched stock byte-for-byte for the AVC BBC2 sample (1,772,172 bytes) and the HEVC Sony conformance sample (285,279 bytes). [Differential checks](check.py)
