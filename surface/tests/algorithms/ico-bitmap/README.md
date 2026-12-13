# Rewriting an ICO bitmap packet

FFmpeg owns the input, packet and stream metadata. The [registered
demuxer](registered.patch) calls the [Vive worker](source.vive)
when it has read a BMP image. PNG images follow FFmpeg’s original path.
See the [contract](CONTRACT.md) for the palette rules and return values.

The worker reads three little-endian fields before the first write.
For this 1-bit image with an unspecified palette, it records two colors,
sets the pixel offset to 62 and halves the height.

<!-- vive:run -->
```sh
./vive run surface/tests/algorithms/ico-bitmap/source.vive --entry rewrite --inputs hex:000000000000000000000000000000000000010000000200000001000100000000000000000000000000000000000000000000000000 0
```

```json
{"status":"ok","result":[1,1,2],"mutableBytes":[[0,0,0,0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]]}
```

The [direct replay](check.py) compares this worker and the
[module client](modules/README.md) with the same 15 independent byte
histories. Choose a new output directory for the report and generated
programs. Each client runs from source and from a relocated bundle,
through Reference and native C at O0 and O3.

```sh
python3 surface/tests/algorithms/ico-bitmap/check.py /tmp/vive-ico --cc clang
```

## FFmpeg integration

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

The receiver compares complete packet bytes with independent expectations.
It also compares stream fields, metadata and terminal status with stock
FFmpeg. It tests the source and the relocated bundle separately. The
[modular receiver](modules/README.md) uses the same input files, checks
and registered C entry. Each run reports BMP dispatches, palette refusals
and traps.

## Earlier Darwin measurements

These results describe the [earlier workers and runner](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/algorithms/ico-bitmap).

On Darwin arm64, the direct byte replay exited 0 with 30 Reference and
60 native observations. The application replay exited 0. Across 11 containers,
each route returned ten packets. Each Surface mode ran the worker eleven
times, including three ordinary refusals and zero traps. The short image
failed during host I/O, before dispatch. In the mixed BMP/PNG/BMP input only
the two BMP images entered the worker. This includes FFmpeg's existing
first-stream bit-depth update for multi-image files. The study measures
packet behavior; it has no execution-time measurements.

The [Darwin observations](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ico-document-clients-darwin-20261113.tar.gz)
retain complete packet bytes, dispatch counts, process exits, generated
Core/C, and the initial harness failures. The first application replay could
not import its sibling media module in a safe-path Python environment. The
next run reached stock, then failed to compile the replacement demuxer
without FFmpeg's private build flags. The corrected replay exited 0.

```sh
python3 scripts/artifacts.py restore ico-document-clients-darwin --from release
packet=.research-cache/evidence/pattern-in-scope/ico-document-clients-darwin-20261113
python3 -O "$packet/saved.py" "$packet"
```
