# VVC intra prediction

The registered FFmpeg VVC decoder uses Surface workers for planar, DC, horizontal, vertical, angular and matrix-based intra prediction at 8, 10 and 12 bits. FFmpeg supplies the neighbour lines, block geometry and destination stride. The Surface tables provide the MIP matrices and angular interpolation coefficients.

To compare a true stock FFmpeg 8.1.1 build with a build configured with `--enable-libvive-vvc-intra-pixels`, set `STOCK` and `VIVE` to their build directories and `SAMPLES` to the FATE sample root. Both builds need the VVC demuxer, parser and decoder and the rawvideo encoder and muxer.

```sh
P="$PWD/ports/ffmpeg/h26x/vvc_intra_pixels"
for build in "$STOCK" "$VIVE"; do
    make -C "$build" -f Makefile -f "$P/probe.mk" vvc-intra-pixels-probe
done
python3 "$P/check.py" "$STOCK" "$VIVE" "$SAMPLES"
```

The direct probe compares padded destination bytes from FFmpeg's registered portable callbacks, including the gaps between rows and both stride directions. The decoder check compares frame counts and raw plane bytes from five public conformance streams. Run `make -C "$build" SAMPLES="$SAMPLES" fate-vvc` in each configured build to check FFmpeg's reference outputs.

`ff_vvc_get_mip_matrix` returns a borrowed pointer into the original immutable matrix bank. The predictor and accessor share the reduced block size and tap count. The `matrices` probe compares all 30 mode addresses and all 4,736 coefficients.
