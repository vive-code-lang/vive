# H.261 and H.263 elementary-stream parsing

`--enable-libvive-legacy-parser` installs the Surface callback in both registered parsers. A rolling 32-bit word carries start codes across input buffers. H.261 searches at every bit alignment and preserves the trailing byte when a second picture starts. H.263 recognizes a byte-aligned 22-bit start code and resets its rolling word. The callback returns a negative boundary offset when part of a start code belongs to the preceding input. The common frame combiner handles buffered input, overread and EOF. [Picture scanner](frame.vive) · [Frame-buffer bindings](short_picture_io.h)

```sh
port=ports/ffmpeg/h26x/legacy_parser
build=/tmp/vive-legacy-parser
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" "$build/link/libvive_legacy_parser.a" \
  "$samples/mpeg4/resize_up-down.h263" "$samples/mpeg4/resize_down-up.h263" \
  "$samples/mpeg4/xvid_vlc_trac7411.h263"
```

On Apple M5 Max the original and Surface scanners matched on 105,472 states, including 3,404 boundaries crossing a chunk. A build that also selected the Surface parser clock and combiner matched 78,866 public parser calls. Two fresh six-picture encoder streams yielded 96 matching decoded pictures across eight chunking and complete-frame settings. Three archived inputs with an H.263 extension were refused by both H.263 decoders across those settings. Their parsed bytes, decoder exit status and per-component diagnostics matched.
