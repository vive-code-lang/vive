# Netpbm image streams

The standalone rawvideo command accepts concatenated P1–P6 images from an `image2pipe` input. The input may be stdin or a regular file. A named `image2` file supplies one image. Same-size plain and raw images can share a stream. The checked pixel converter can also send supported native layouts to RGBA.

The original strict single-image ABI and encoder remain available. [Stream implementation](packet.vive) · [File and pipe adapter](stream.c) · [Strict single-image codecs](README.md)

```sh
vive-ffmpeg -f image2pipe -c:v pgm -i images.pgm -pix_fmt gray -f rawvideo pixels.gray
vive-ffmpeg -f image2pipe -i pipe:0 -frames:v 1 -pix_fmt rgba -f rawvideo pipe:1
vive-ffmpeg -f image2pipe -c:v ppm -i pipe:0 -s 320x180 -sws_flags bilinear -pix_fmt rgb24 -f rawvideo pipe:1
```

`pnm_packet` takes a byte view and an EOF flag. A ready result returns status 1, kind, width, height, MAXVAL, raster offset, pixel byte count and packet byte count. A valid incomplete prefix returns status 0 and zeroes the remaining results. An impossible prefix, or a truncated packet at EOF, refuses without changing the caller's result words. `pnm_packet_decode` returns the pixel count and exact consumed count separately. Its input may include the next image. [Native ABI](codec.h)

A raw P4–P6 packet ends at its last raster byte, including bitmap row padding. A plain P1–P3 packet ends before the next `P` outside an LF-terminated comment, or at EOF. Its pixel reader separately sees digits inside raster comments. The checked reader implements both behaviors of FFmpeg 8.1.1, including its four header separators, decimal-prefix fields, mono digit parity and fixed-point narrowing of raw samples above MAXVAL. For example, the input `1 # 19\n2 3\n` for a three-sample P2 raster yields 1, 19, 2. In a P5 MAXVAL field `255#header note 923\n`, stock consumes through the first space and the first three pixel bytes are `not`. [Pinned packet parser](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pnm_parser.c) · [Header reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pnm.c) · [Pixel decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/pnmdec.c)

With `-xerror` a rejected packet ends decoding. Without it, the stream can skip a rejected packet with a known boundary. The default returns status 69 if more than two thirds of the decoded or rejected input frames failed. The default rawvideo output fills unit-rate gaps. For distinct images A and B separated by one rejected packet, the bytes represent A, B, B. With two rejected packets they represent A, A, B, B. The checked cadence procedure also implements the median repeat at EOF. A finite `-frames:v` limit counts output images, including repeats. Vive stops at the requested image immediately. Pinned FFmpeg can already have submitted a later bad image and can report its error even for `-frames:v 1 -xerror`. [Decoder policy](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/ffmpeg_dec.c) · [Rawvideo frame timing](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/fftools/ffmpeg_filter.c)

The command opens its destination only after it decodes and converts the first image. Earlier complete images stay visible if a later image fails. The host retains the current packet and reuses its storage. When skipping a rejected plain packet, it releases the scanned bytes and carries the comment state across reads. On this arm64 run, 1, 8,192 and 131,072 two-pixel images each used a peak of 32,770 bytes of explicit stream storage. A valid 1.1 MB plain packet grew that storage to 2,097,154 bytes. A 2.1 MB comment inside a rejected packet between two good frames used 32,772 bytes. These counts cover the stream adapter's allocations for native PGM output. The positive plain parser may rescan retained input after a short read. [Allocator probe](packet_workspace.c) · [Measured results](packet_results.json)

The CLI fixes raw output dimensions at the first complete frame, or the requested output `-s WxH`. Later size changes use checked bicubic resizing; `-sws_flags neighbor|bilinear|bicubic` also selects the checked filter. A 3×2 PGM followed by a 1×1 PGM now produces two complete 3×2 images, including when the writer keeps stdin open. Changing dimensions and pixel layout together is qualified for RGB24↔RGBA. Other mixed operations refuse with any earlier complete frames retained. Named `image2` inputs provide one image, while `image2pipe` accepts concatenated frames. [Resize profile and bounds](../swscale/geometry.md) · [Whole-file and pipe tests](geometry_cli_check.py) · [Results](geometry_results.json)

The first PNM packet checkpoint retained the earlier size-change refusal in its historical receipt. The CLI retains explicit first-decoder family checking. Valid P7 uses the separate PAM implementation. The pinned PAM image2pipe parser can reject 1-bit PAM even when stock's named-image demux accepts it. Integer overflow in the platform's `atoi`, byte-for-byte recovery from arbitrary corrupt headers and image2 filename-pattern expansion are outside this packet profile. The numeric multi-million-duplicate threshold was checked directly, without running a multi-million-frame FFmpeg command. [Original packet results](packet_results.json) · [PAM](../pam/README.md)

## Replay

Build the 8.1.1 stock FFmpeg and adjacent FFprobe. Point `NATIVEC` at the Core compiler and `STOCK` at the stock FFmpeg executable. The recorded run used nativeC revision `fc5d5d5307b5efda65744ae73528238c06740a34`. The producer receipt identified the stock FFmpeg revision shown above. The direct and CLI tests used the same five emitted packet C units.

```bash
work=$(mktemp -d)
python3 ports/ffmpeg/build.py --native-c "$NATIVEC" --out "$work/release"
python3 ports/ffmpeg/build.py --native-c "$NATIVEC" --sanitize --out "$work/asan"
units=(pnm_packet pnm_packet_decode pnm_packet_tail pnm_packet_recover pnm_packet_cadence)
generated=()
for unit in "${units[@]}"; do generated+=("$work/release/$unit.c"); done
cc -shared -fPIC -O2 -I core/runtime "${generated[@]}" -o "$work/packets.so"
python3 ports/ffmpeg/pnm/packet_check.py --reference "$STOCK" \
    --library "$work/packets.so" --cli "$work/release/vive-ffmpeg" \
    --sanitized-cli "$work/asan/vive-ffmpeg" --sanitize-c "${generated[@]}" \
    --runtime core/runtime --workspace-dir "$work/release" --report "$work/results.json"
```

The replay checks the actual registered PBM, PGM and PPM parsers at pipe read sizes of 1, 7 and 4096 bytes. It compares both packet bytes and decoded samples, probes every proper live prefix of six first packets, and reads the first image with the writer still open. It also compares the complete normal and instrumented commands against stock for errors, output caps and presentation gaps. [Replay driver](packet_check.py) · [Exact-bound sanitizer probe](packet_sanitize.c)

Run the geometry integration on both public executables with
`python3 ports/ffmpeg/pnm/geometry_cli_check.py --stock "$STOCK" --cli "$work/release/vive-ffmpeg" --sanitized-cli "$work/asan/vive-ffmpeg" --report "$work/geometry-results.json"`.
