# RealVideo picture timestamps

The registered RV30/RV40 parser reads the first slice header of each packet. [picture.vive](picture.vive) decodes the picture type and 13-bit presentation timestamp. A timestamped I or P picture anchors the clock. Pictures without container timestamps advance from that anchor, and B pictures count backward across wraparound. Truncated packets retain the previous parser state. FFmpeg keeps ownership of the packet throughout parsing.

Build with the pinned FFmpeg 8.1.1 archive and compare the registered parser with stock.

```sh
P=ports/ffmpeg/rv34_parser
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/check.py" "$OUT/stock" "$OUT/link"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-rv30 fate-rv40
```

The direct comparison carries history across packets and checks the parser’s clock, picture type, and returned packet view. The two FATE samples check timestamps and decoded frames together.
