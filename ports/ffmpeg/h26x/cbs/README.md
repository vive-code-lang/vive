# Common coded bitstreams

FFmpeg’s AVC, HEVC and VVC coded-bitstream readers and writers share this
Surface implementation. [golomb.vive](golomb.vive) handles signed and unsigned
exponential-Golomb fields, range checks and truncated suffixes. The FFmpeg
adapter commits the exact cursor movement and forwards the trace at the same
point as the original reader. An out-of-range decoded field still produces a
trace, and the destination retains its incoming value.

[wire.vive](wire.vive) handles RBSP trailing bits, aligned and unaligned slice
copies, start codes and emulation prevention. [fragment.vive](fragment.vive)
retains NALs in input order, preserves their buffer references and assembles complete fragments.
FFmpeg supplies the native bit-reader and writer storage, allocator, logging and
buffer-reference interfaces.

HEVC base-layer edits retain enhancement NALs. The codec reader leaves
unsupported enhancement syntax in its encoded form. Their VCL and SEI bytes
can then pass through editing, timestamp calculation and output assembly.
The [native correction](native-hevc-layers.patch) applies the same rule to
FFmpeg's original implementation.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.cbs.build /tmp/h26x-cbs/link
python3 ports/ffmpeg/h26x/cbs/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the AVC, HEVC and VVC raw demuxers, muxers, parsers, decoders, metadata
filters, `trace_headers` and `framecrc` in both builds. The checked build also
uses `--enable-libvive-h26x-cbs`. The check compares cursor and trace records,
unaligned output and canaries, empty and escaped fragments, allocations and
reference counts. It then runs all three metadata filters on real streams,
compares header traces, and checks upstream FATE frame references.
