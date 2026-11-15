# Named image demuxers

FFmpeg 8.1.1 can run its 36 named image demuxers with checked Vive probe, stream initialization and packet transaction procedures.

The original FFmpeg registrations and programs select them with `--enable-libvive-imagepipe` in FFmpeg’s ordinary LGPL 2.1-or-later configuration. FFmpeg supplies the common option and pixel-format tables, AVStream and AVPacket storage, AVIO reads and seeks, packet padding, parsers and codec implementations. The generic image2 and image2pipe registrations and the JPEG XL registration use their upstream callbacks. [Packet transaction](packet.vive) · [Format probes](formats.vive) · [Registered adapter](imagepipe_adapter.h)

The packet procedure owns an allocated packet until it is published or discarded. It controls rewind and retry, preserves error returns, and checks the image count, image number and timestamp before publishing them together. The probe preserves the PGM suffix distinction and rejects XWD rows whose required byte count overflows the upstream 32-bit calculation. The registered callback tests cover ordinary reads, packet disposal, signed-counter overflow, malformed input and complete original program paths. [Direct callback tests](transaction_check.py) · [Source-level controls](transaction_controls.py) · [Qualification](qualification.json)

The full ordinary and sanitized corpus was run with FFmpeg’s version-3 option enabled. A fresh build in ordinary LGPL mode linked the same provider and registered adapter machine code. FFprobe returned the original PNG, JPEG and DPX packet bytes through files and stdin, and FFmpeg decoded the same pixels as stock. The qualification record identifies the executables for each run.

Build the Core native exporter in the project's core directory with lake build nativeC. The following commands use the pinned FFmpeg source archive described by the upstream build and the original FFmpeg FATE sample collection. Both output programs are standalone. [Upstream build](../upstream/README.md)

~~~sh
d=ports/ffmpeg/imagepipe
build=/tmp/vive-named-images
python3 "$d/build.py" stock --archive "$FFMPEG_ARCHIVE" --out "$build" --cc clang-18 -j 4
python3 "$d/build.py" vive --archive "$FFMPEG_ARCHIVE" --out "$build" --cc clang-18 -j 4
python3 "$d/fixtures.py" --ffmpeg "$build/stock/ffmpeg" --samples "$FATE_SAMPLES" --out "$build/fixtures"
python3 "$d/transaction_check.py" --stock "$build/stock" --vive "$build/vive" --work "$build/direct"
python3 "$d/header_check.py" --stock "$build/stock" --vive "$build/vive" --work "$build/headers"
python3 "$d/probe_check.py" --stock "$build/stock" --vive "$build/vive" --fixtures "$build/fixtures" --work "$build/probes"
python3 "$d/transaction_controls.py" --vive "$build/vive" --fixtures "$build/fixtures" --work "$build/mutations" --native core/.lake/build/bin/nativeC --runtime core/runtime --cc clang-18
python3 "$d/media_check.py" --stock "$build/stock" --vive "$build/vive" --fixtures "$build/fixtures" --samples "$FATE_SAMPLES" --work "$build/media"
~~~

Repeat both builds in a fresh output directory with --sanitize for fatal ASan/UBSan qualification. The media fixture tool combines original FATE packets with deterministic encoder inputs and small authored samples. It also prepares the independent JPEG XL control. The focused FFmpeg configuration decodes 34 named formats. Use an SVG-capable FFmpeg and SvtJpegxsDecApp to check the other two original packets independently. [External pixel comparison](external_pixels.py)
