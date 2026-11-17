# Packet timestamp expressions

The registered `setts` bitstream filter holds one packet of lookahead. [Surface source](setts.vive) selects the expression for each output field, fills all 21 named AVExpr variables and applies the requested output time base before or after evaluation. It uses the [checked time arithmetic](../../avutil/time/time.vive) for integer rescaling and the active floating-point rounding mode when converting packet timestamps to expression values.

The filter evaluates the shared timestamp and duration expressions with `TS` set to the current DTS. A PTS override sees the current PTS in `TS`. A DTS override sees the current DTS. A flush clears FFmpeg's queued input. The filter retains its buffered current packet, timestamp history and AVExpr registers. At EOF it can still emit that current packet using the empty receive shell for the next timestamps.

The [native adapter](setts_adapter.h) binds FFmpeg's opaque AVExpr parser and evaluator, host packet allocation, field access and reference operations. FFmpeg owns option registration and closes the packet shells and expression trees. Surface rounds the expression results with `f64.llrint`. The checked packet worker decides which references to move or copy and releases the output reference if saving the previous output fails.

## Reproduce the comparison

Build FFmpeg 8.1.1 at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` with `--enable-bsf=setts` in each build. The [registered package](../../upstream/packages/bsf_setts.py) supplies the patch, header and archive for the checked build's `--enable-libvive-bsf-setts` option. The client links against static FFmpeg libraries in each configured build directory.

```sh
python3 ports/ffmpeg/bsf/setts/check.py \
    --stock "$stock" --checked "$checked" --exports "$link" --out "$work/api"
```

The [public API client](probe.c) compares returned and retained packet references, two side-data blocks, payloads, flags, stream and timing fields, option errors, four rounding modes, expression order and persistent AVExpr registers. Separate clients inject refusal into each of the three shell allocations and both outgoing packet references. The checker saves the matched traces and reports the counts and inspected callback imports.

With the upstream `apng/clock.png` sample, configure `--samples` and enable the FFmpeg CLI, APNG demuxer, PNG and APNG decoders, framecrc muxer, zlib, file and pipe protocols. Run `make fate-ffmpeg-setts-bsf` in each build to compare the stream-copy command against FFmpeg's framecrc reference.
