# Registered H.264 parser

Configure FFmpeg 8.1.1 with `--enable-libvive-avc-parser` to run its registered
H.264 parser in Surface. The same parser serves elementary Annex B streams and
length-prefixed AVC packets. It remembers split start codes and slice prefixes
between calls to `av_parser_parse2`.

- [Framing](framing.vive) separates access units and handles a boundary whose
  start code began in the previous input buffer.
- [Packet scheduling](packet.vive) drives NAL extraction, picture selection,
  one-shot parsing, DTS/PTS reconstruction, initialization and cleanup.
- [Slice metadata](slice.vive) reads slice syntax, selects parameter sets,
  computes crop/format, and publishes picture structure, field order and
  repeat count.
- [Reference marking](mmco.vive) walks reference list edits and memory
  management operations and recognizes the reset that changes picture order.

The parser borrows the padded NAL bytes and reads slice fields and Exp-Golomb
values directly in Surface. The C adapter synchronizes the bit position when
calling FFmpeg's shared parameter-set, reference-count and SEI services. It
also supplies allocation, logging and the buffered-frame API. Pictures still run through the configured H.264
decoder. The port preserves its registered parser ABI and works alongside
the independent H.264/HEVC NAL and decoder providers.

## Run

From the repository root, pass the pinned FFmpeg source archive to the paired
builds. The differential uses the public parser API and compares consumed
input, complete packet bytes and metadata on file and fragmented streams. It
also decodes progressive, MBAFF and lossless pictures from files and pipes.
The I_PCM fixture has independently known decoded pixels.

```sh
port=ports/ffmpeg/h26x/avc_parser
out=/tmp/avc-parser
python3 "$port/build.py" stock --out "$out" --archive "$archive"
python3 "$port/build.py" vive --out "$out" --archive "$archive"
python3 "$port/check.py" "$out/stock" "$out/vive"
```

With the upstream FATE corpus, run the H.264 tests selected by each matching
configuration. Put the make output and build products outside the repository.

```sh
for mode in stock vive; do
  make -s -C "$out/$mode" "SAMPLES=$samples" fate-list |
    awk '/^fate-(h264|mov-h264)/' |
    xargs make -C "$out/$mode" "SAMPLES=$samples"
done
```

Two smaller tests isolate the timestamp scheduler and the reference-marking
reader. The latter checks the exact bit offset and diagnostics on success,
truncation and invalid requests.

```sh
s="$out/stock"
cc -std=c17 -O2 -I"$s" -I"$s/src" -I"$port" "$port/packet_clock_check.c" \
   "$out/link/libvive_avc_parser.a" "$s/libavutil/libavutil.a" -lm -o "$out/clock"
"$out/clock"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$s" -I"$s/src" -I"$port" -I"$port/.." "$port/mmco_check.c" \
   "$out/link/libvive_avc_parser.a" "$s/libavcodec/libavcodec.a" "$s/libavutil/libavutil.a" \
   -lpthread -lm -lz -o "$out/mmco"
"$out/mmco"
```
