# Sorenson Video 1 encoder

[vectors.vive](vectors.vive) searches the six-stage codebooks, compares the cost of splitting each tile and restores speculative bit writers when the parent wins. It reconstructs the chosen quantized samples for use by subsequent pictures. [plane.vive](plane.vive) replicates input borders, schedules motion estimation, and chooses intra, inter, or skipped macroblocks. It preserves the different tie rules for inter and skip.

[stream.vive](stream.vive) initializes per-plane storage, writes fixed and custom frame sizes, rotates reference pictures, and emits the ordered bitstreams with 32-bit padding. The native adapter supplies FFmpeg's frame and packet allocation, bit writer, and registered MPEG motion and pixel primitives.

```sh
P=ports/ffmpeg/svq1_encode
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-vsynth1-svq1 fate-vsynth2-svq1 fate-vsynth3-svq1 fate-vsynth_lena-svq1
```

The direct comparison checks recursive quantizer scratch, distortion, reconstructed samples and committed bits. Public tests compare packet bytes and cross-decode them, including odd plane sizes, negative input strides, motion-search options, frame quality, bit-exact identification and a recoverable packet allocation failure.
