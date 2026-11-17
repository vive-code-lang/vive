# VVC display and timing syntax

[vui.vive](vui.vive) reads and writes video usability information, default
colour and sample location values, and bit-aligned VUI payload extensions.
[timing.vive](timing.vive) handles decoded-picture buffer limits, the decoder
timing model for each output layer set, and SPS range-extension flags.
[fields.vive](fields.vive) describes field widths, bounds and signedness for
these procedures. FFmpeg supplies the typed structures, tracing and allocator.

The pinned FFmpeg template decodes video coding layer (VCL) scheduling
information into the NAL scheduling table. A stream with NAL rate value 1 and
VCL rate value 9 ends up with 9 and 0. Writing that state expands a 26-bit
schedule to 32 bits. Surface keeps the two tables separate and recovers the
original 26 bits. [The native correction](native-vcl-hrd.patch) also applies
to the FFmpeg fallback.

A decoded-picture-buffer latency can range up to 4,294,967,294. FFmpeg's
8-bit field discards the high bits. Both builds now use a 32-bit field and
reproduce the complete codeword. The checker covers 256, 65,539 and the
maximum. [Decoder-buffer field width](native-dpb-latency.patch)

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_timing.build /tmp/vvc-timing/link
python3 ports/ffmpeg/h26x/vvc_cbs_timing/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC decoder, parser, raw demuxer and muxer, metadata filter and
`trace_headers` for the registered stream checks. Enable
`--enable-libvive-vvc-cbs-timing` for Surface. The checker builds its two
distinct CPB schedules directly from bit fields and compares both corrected
implementations. It compares the other fields, cursors, allocation failures,
unit rewrites and traces against the original FFmpeg build.
