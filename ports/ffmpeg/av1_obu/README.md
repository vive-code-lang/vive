# AV1 packet readers and filtering

The AV1 provider parses OBU headers and payload lengths, then selects which units belong in MOV, Matroska and AVIF packets. FFmpeg owns packet storage and I/O.

The second procedure counts payload bits. Tile groups, frames and tile lists use every bit. Other units remove trailing zero bytes with the standard library’s `byte_trim_end`, then discard the stop bit and its padding. A bit count that exceeds FFmpeg’s signed result returns a range error. FFmpeg owns the packet throughout.

Build the provider from the Vive checkout with a normal `nativeC` compiler and Clang.

```sh
export VIVE_STDLIB="$PWD/core/std"
python3 ports/ffmpeg/av1_obu/build.py /tmp/vive-av1-obu --cc clang-18
```

Apply `ffmpeg.patch` to an FFmpeg 8.1.1 source tree. Add the following options to its normal configuration.

```sh
--cc=clang-18 --enable-version3 --enable-libvive-av1-obu \
  --extra-cflags=-I/tmp/vive-av1-obu --extra-ldflags=-L/tmp/vive-av1-obu
```

The compiler returns each result as a typed C value. It emits C declarations for external callers and lets Clang inline the same procedures in a local build. Pass `--no-local-exports` to use the external archive alone. The original pointer form of `vive_av1_obu_header` remains available to existing callers. The registered `extract_extradata` and `remove_extra` filters, raw OBU demuxer, and MP4 and Matroska writers all reach these readers.

The buffered filter borrows the input when the retained units are contiguous. Otherwise FFmpeg allocates a destination and writes the selected ranges. The streaming filter writes each retained unit in its original order, including units emitted before a later parse error.

The configuration-record reader decodes the fixed four-byte AV1CodecConfigurationRecord prefix. The registered FFmpeg reader continues through any appended OBUs.

The sequence payload reader handles operating points, timing, frame tools and color configuration. MOV and RTP receive the thirteen parsed fields and the original final-length status. Truncated sequences retain their partially decoded fields. The physical view ends at the end of the containing packet, including any following OBU.

The sequence reader and configuration writer share a checked OBU scan. The reader takes the first sequence header. The writer retains sequence and metadata OBUs in order, rejects a second sequence, and packs the four-byte record in Vive. FFmpeg keeps the original dynamic AVIO buffer and writes the optional sequence header and collected metadata in their original order.

The raw OBU and Annex B demuxers identify AV1 using the checked probes in `probe.vive`. Both require a temporal delimiter followed by a sequence header and a frame. Raw OBU probing can recognize a complete frame header before its payload arrives. Annex B also checks the nested temporal-unit, frame-unit, and OBU lengths.

Raw OBU packet retrieval uses the same checked header decoder as format detection. The decoder returns the declared packet span, payload size, and OBU type from the bytes available in the header. FFmpeg then reads the declared packet through AVIO.
