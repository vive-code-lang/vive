# PCM packet rechunking

Use `pcm_rechunk` to regroup PCM packet samples for the destination format. D-Cinema, MXF and GXF muxers can invoke it automatically. The Vive code selects whether to move, split or append a packet, advances known timestamps and chooses the silence byte for padding. FFmpeg supplies `AVPacket` storage, reference counts, property copying, byte transfers and timestamp rescaling. [Packet flow](filter.vive) · [Sizing and timing policy](policy.vive) · [FFmpeg adapter](pcm_rechunk_vive_adapter.h)

A newly allocated chunk stays live until its properties have been copied or its reference has been released. Allocation, property copy, fetch and reference operations take the checked failure edge on an FFmpeg error. A partial packet survives `EAGAIN`. The direct Surface caller exposes sizing as `Result[Width,Invalid]`, with error code 22. [Surface caller](surface/width_direct.vive)

Run from the repository root with the pinned FFmpeg archive, a built Vive Core, NASM and a C compiler. Both builds produce `ffmpeg` and `ffprobe`. The default compiles the checked entries into the registered FFmpeg caller. `--external-exports` builds an archive-call comparison.

```sh
port=ports/ffmpeg/bsf/pcm_rechunk
for mode in stock vive; do
    python3 "$port/build.py" "$mode" --out "$BUILD" --archive "$ARCHIVE" --core "$CORE" --cc "$CC" -j 2
done
python3 "$port/check.py" --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$BUILD/api" --arithmetic
python3 "$port/controls.py" --build "$BUILD/vive" --core "$CORE" --native "$CORE/.lake/build/bin/nativeC" \
    --cc "$CC" --work "$BUILD/controls" --report "$BUILD/controls.json"
python3 "$port/products.py" --build "$BUILD" --originals "$SAMPLES" --mxf "$SAMPLES/mxf" \
    --lavf "$LAVF" --work "$BUILD/media" --report "$BUILD/media.json"
```

`SAMPLES` supplies the upstream D-Cinema and MXF originals. `LAVF` supplies stock FATE’s `lavf.mxf_d10` and `lavf.gxf`. The Clang 18 comparison passed 101 registered contexts over 21 codec IDs, with six injected failures and 120 reads from retained packets. Nineteen media cases matched across 24,403,658 container bytes. Both builds passed `fate-d-cinema-demux`, `fate-pcm_dvd-16-5.1-96000` and `fate-dcinema-encode`.

Changing only the Vive source changed the observed packet boundaries, tail bytes, timestamps and `EAGAIN` behavior in the corresponding controls. Removing the release on a properties error made the compiler reject the program. The arithmetic probes retain stock’s process result separately for inputs with signed overflow. This comparison collected no performance measurements.
