# Coded-bitstream input and output

[context.vive](context.vive) opens a codec from the configured registry, applies
its private options and releases its resources. [input.vive](input.vive)
borrows a referenced packet or copies unreferenced data with zero padding. It
splits the fragment and decodes the selected units. An unsupported unit
retains its payload. A retryable unit discards partially decoded content.

[output.vive](output.vive) retries a full bit writer, records padding on the last
byte, assembles the fragment, and publishes packet or extradata ownership in
FFmpeg's order. The adapters expose typed FFmpeg fields, reference operations,
logging and each registered codec's syntax callbacks. The MP4 muxer's private
CBS copy builds the same context and input procedures in its own namespace.

```sh
PYTHONPATH=ports/ffmpeg python3 -m cbs.io.build /tmp/cbs-io/link
python3 ports/ffmpeg/cbs/io/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use matching FFmpeg builds with H.264, AV1 and VP9 metadata filters, H.264 and
IVF inputs and outputs, and MP4 muxing. Enable `--enable-libvive-cbs-io` in
the Surface build. The checker compares both CBS instances, including absent
extradata, reference identity, allocation failure, buffer growth, partial
writes and a codec that changes the selected unit types during reading. It
rewrites real streams and compares the encrypted MP4 emitted through the
private AV1 reader.
