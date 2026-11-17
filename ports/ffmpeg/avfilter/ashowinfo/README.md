# Audio frame information

The registered `ashowinfo` filter computes each plane's zero-seeded Adler-32
checksum in Surface and combines the sums in channel order. It logs timestamps,
format, rate and layout, decodes matrix encoding, downmix, replay gain and
audio service side data, and forwards the original frame.

[showinfo.vive](showinfo.vive) owns the checksum, message selection,
signed and unsigned replay-gain scaling, and frame custody. The adapter reads
FFmpeg structures and calls its layout, timestamp and logging APIs.

Run these commands from the repository root with the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.ashowinfo.build stock --out /tmp/ashowinfo --archive ffmpeg.tar.gz
python3 -m avfilter.ashowinfo.build vive --out /tmp/ashowinfo --archive ffmpeg.tar.gz
python3 -m avfilter.ashowinfo.check /tmp/ashowinfo/stock/ffmpeg /tmp/ashowinfo/vive/ffmpeg --native
```

The CLI checks packed and planar U8, S16, S32, S64, float and double,
including 16-channel planes. The native observer also checks malformed and
unknown side data, signed and unsigned replay gain under four rounding modes,
and sample-buffer identity.
