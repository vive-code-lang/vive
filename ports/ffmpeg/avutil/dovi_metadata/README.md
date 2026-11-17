# Dolby Vision metadata records

[metadata.vive](metadata.vive) creates the public configuration and metadata records and finds the first extension of a requested level. The search uses the stride stored in the metadata. Its [adapter](dovi_metadata_adapter.h) supplies the concrete FFmpeg record layouts and allocator.

```sh
python3 ports/ffmpeg/avutil/dovi_metadata/build.py stock --archive "$archive" --out "$out"
python3 ports/ffmpeg/avutil/dovi_metadata/build.py vive --archive "$archive" --out "$out"
python3 ports/ffmpeg/avutil/dovi_metadata/check.py "$out/stock" "$out/vive" "$out/link"
make -C "$out/vive" fate-hevc-dv-rpu SAMPLES="$samples"
```

The public API check compares allocated record bytes, refused allocations and lookup results across four extension strides. It includes empty records, missing levels and repeated levels.
