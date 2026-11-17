# VVC adaptive loop filter control

The decoder saves unfiltered edge strips before it changes a picture. `borders.vive` uses those strips to supply neighboring samples to each filter. At a closed edge it repeats the subblock's own samples, including at the corners. The same code handles byte and 16-bit samples and signed frame pitches.

`ctu.vive` decides which CTU edges close at picture, tile, slice and subpicture boundaries. It splits a CTU at signalled horizontal and vertical virtual boundaries, selects the fixed or signalled luma coefficient bank, and issues the luma, chroma and cross-component filter calls. FFmpeg supplies the frame storage, parsed parameter sets and registered ALF DSP table. The checked pixel filters behind that table are in [vvc_alf](../vvc_alf/README.md).

Build the reference and checked decoders and compare all active planes, cache strips and guards against the original FFmpeg 8.1.1 callbacks. The direct client varies bit depth, chroma format, pitch direction, virtual boundaries, picture-edge crop, filter flags and missing cross-component parameter sets.

```sh
P=ports/ffmpeg/h26x/vvc_alf_control
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$OUT"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$OUT"
python3 "$P/check.py" "$OUT/stock" "$OUT/vive"
make -C "$OUT/vive" SAMPLES="$SAMPLES" fate-vvc
```
