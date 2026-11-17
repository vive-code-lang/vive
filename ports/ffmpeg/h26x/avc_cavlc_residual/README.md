# H.264 CAVLC residuals

Enable `--enable-libvive-avc-cavlc-residual` in the pinned FFmpeg 8.1.1
software decoder to read the coded block pattern and QP change in Surface.
The same worker selects frame or field scans, schedules every coefficient
list for monochrome, 4:2:0, 4:2:2 and 4:4:4, and publishes the nonzero
counts used for deblocking.

The native adapter gives the worker FFmpeg's padded bit view and exposes
coefficient storage, the quantization matrices and the existing block reader.
In an 8×8 transform four CAVLC lists write into one block. In 4:2:2 chroma
the second group advances four blocks in coefficient storage and eight
indices in the nonzero cache. Both addresses are explicit in
[residual.vive](residual.vive). The scheduler can call the stock coefficient
reader or the checked reader from the `libvive-h264-cavlc` provider.

```sh
port=ports/ffmpeg/h26x/avc_cavlc_residual
python3 "$port/build.py" stock --out "$out" --archive "$archive"
python3 "$port/build.py" vive  --out "$out" --archive "$archive"
python3 "$port/check.py" "$out/stock" "$out/link"
make -s -C "$out/vive" "SAMPLES=$samples" fate-list |
  awk '/^fate-(h264|mov-h264)/' | xargs make -C "$out/vive" "SAMPLES=$samples"
```

The direct comparison uses the original FFmpeg scheduling function with an
observing coefficient reader. It checks the order of calls, scan and matrix
choice, destination address, bit cursor, QP, coded-block flags, coefficient
memory, caches and diagnostics. Injected failures stop after earlier blocks
have been written. Upstream FATE exercises the real coefficient reader.
