# MPEG-TS Dolby Vision descriptors

The program map table decoder reads the same four-byte [configuration prefix](../dovi_isom/fields.vive) as MP4 and Matroska. A transport descriptor can also carry a 13-bit dependency PID when the base layer is absent. [descriptor.vive](descriptor.vive) preserves the input cursor and side-data ownership if allocation or attachment fails.

```sh
python3 ports/ffmpeg/avformat/dovi_ts/build.py stock --archive "$archive" --out "$out"
python3 ports/ffmpeg/avformat/dovi_ts/build.py vive --archive "$archive" --out "$out"
python3 ports/ffmpeg/avformat/dovi_ts/check.py "$out/stock" "$out/vive" "$samples"
```

The check compares profile-7 streams in the upstream MPEG-TS sample and calls the registered descriptor parser with short, extended and repeated records under allocation and attachment failures.
