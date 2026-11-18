# Pixel block readers

FFmpeg’s encoders and public AVDCT interface use `PixblockDSPContext` to read 8×8 blocks. With `--enable-libvive-pixblockdsp`, both aligned and unaligned entries call the [Surface workers](blocks.vive). A getter widens byte samples or copies all 16 bits of a native sample for depths 9 through 16. The residual callback always subtracts two byte planes. A negative stride walks the source rows backwards. The FFmpeg-facing adapter borrows each input from its lowest address and passes the logical first-row offset. [FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pixblockdsp.c)

Set `FFMPEG_ARCHIVE` to the pinned FFmpeg 8.1.1 source archive. Run from the Vive repository root.

```sh
out=/tmp/vive-pixblockdsp
for mode in stock vive; do
  python3 ports/ffmpeg/pixblockdsp/build.py "$mode" --out "$out" --archive "$FFMPEG_ARCHIVE" --core core
done
python3 ports/ffmpeg/pixblockdsp/check.py "$out/stock" "$out/vive"
```

On M5 and Xeon Platinum 8573C, 3,840 direct calls matched stock across twelve depths, signed strides, both alignments and native or disabled CPU optimizations. Each machine also produced identical MPEG-2 and 10-bit DNxHR HQX bitstreams and 30 decoded frames over file and pipe. An instrumented M5 run counted 612 byte loads, 40,320 wide loads and 1,116 residual calls during those two encodes. Five upstream M5 FATE references passed in both builds, including three DNxHR edge dimensions and a 720p 10-bit encode.
