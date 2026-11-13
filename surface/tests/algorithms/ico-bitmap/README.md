# ICO bitmap packets from a Surface header snapshot

The [Surface worker](source.vive) captures the original DIB height, depth and
palette in a private record. It selects the palette and writes the BMP pixel
offset and halved height into the same packet. Its native entry returns scalar
outcome fields. FFmpeg allocates the packet, reads the DIB and owns the stream
metadata. The [test substitution](registered.patch) calls the worker at the
registered ICO demuxer's BMP site. PNG packets follow the original FFmpeg path.
The [contract and upstream pin](CONTRACT.md) explain the palette limit and
error behavior.

Run the [15 direct byte histories](check.py) with Core's pinned Lake on PATH:

```sh
python3 surface/tests/algorithms/ico-bitmap/check.py --cc clang
```

For the registered demuxer, configure a separate build of FFmpeg revision
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. From its empty build directory:

```sh
"$FFMPEG_SOURCE/configure" --disable-everything --disable-programs --disable-doc \
  --disable-debug --disable-autodetect --disable-network --enable-demuxer=ico \
  --enable-protocol=file --disable-x86asm --cc=clang --host-cc=clang
make libavformat/libavformat.a libavcodec/libavcodec.a libavutil/libavutil.a
```

From the Vive root, run:

```sh
python3 surface/tests/algorithms/ico-bitmap/integration.py \
  "$FFMPEG_SOURCE" "$FFMPEG_BUILD" --cc clang --report /tmp/ico-observations.json
```

The receiver builds the original demuxer into one observer and links the
normal inline and shared Surface products into two others. It checks complete
packet bytes against independent expectations, then compares stream fields,
metadata and return status with stock. Per-call counters distinguish actual
BMP dispatch, checked palette refusal and trap.

On Darwin arm64, the direct byte replay exited 0 with 30 Reference and
60 native observations. The application replay exited 0. Across 11 containers,
each route returned ten packets. Each Surface mode ran the worker eleven
times, including three ordinary refusals and zero traps. The short image
failed during host I/O, before dispatch. In the mixed BMP/PNG/BMP input only
the two BMP images entered the worker. This includes FFmpeg's existing
first-stream bit-depth update for multi-image files. The study measures
packet behavior; it has no execution-time measurements.
