# MPEG-4 elementary stream descriptors

MOV and CAF call `ff_mov_read_esds` to read elementary stream and decoder configuration descriptors. MPEG-TS and other consumers also use the shared descriptor entry points. Select `--enable-libvive-mp4-descriptors` to route all five through [descriptors.vive](descriptors.vive). The [registered object type table](objects.vive) preserves FFmpeg’s muxing preference when a codec has multiple tags.

The reader decodes the four-octet base-128 length, consumes optional ES ID, URL, dependency and clock fields, and updates the stream's codec, channel layout, sample rate and bitrate. AAC AudioSpecificConfig goes through libavcodec’s shared MPEG-4 audio parser. MPEG-1/2 Audio has no decoder-specific payload to consume. A truncated descriptor leaves the same partial fields and AVIO cursor as the pinned FFmpeg reader.

```sh
python3 ports/ffmpeg/mov/descriptors/check.py STOCK CANDIDATE --out /tmp/mp4-descriptors
```

The test calls the five original APIs, injects read and allocation failures, and compares diagnostics, publication of ES IDs during AVIO callbacks, extradata and final stream fields. The CAF input suite also exercises the shared reader with original compressed media.
