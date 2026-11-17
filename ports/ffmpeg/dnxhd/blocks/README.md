# VC-3 encoder block extraction

The DNxHD and DNxHR encoder turns a 16×16 input region into eight 8×8 transform blocks for 4:2:2, or twelve for 4:4:4. [Surface](layout.vive) selects each plane, block position, coding order and edge treatment. A 1080-line progressive picture clears the four unused bottom blocks. An interlaced field reads four rows and reflects them to complete its blocks. The adapter borrows FFmpeg’s input and edge storage and invokes the selected pixel, edge and clear callbacks. [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/dnxhdenc.c)

```sh
p=ports/ffmpeg/dnxhd/blocks
out=/tmp/vive-dnxhd-blocks
for mode in stock vive; do
  python3 "$p/build.py" "$mode" --out "$out" --archive "$FFMPEG_ARCHIVE" --core core
done
python3 "$p/check.py" "$out/stock" "$out/vive"
```

M5 and Xeon Platinum 8573C each matched 576 macroblocks across positive and negative strides, 8- and 10-bit samples, both chroma layouts, field and frame input, and enabled or disabled edge padding. Six upstream FATE encoder references passed in both builds on each machine, including 8- and 10-bit 1080i, 720p 10-bit and three DNxHR edge dimensions.
