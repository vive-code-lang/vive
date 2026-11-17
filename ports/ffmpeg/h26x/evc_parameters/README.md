# EVC parameter sets

The EVC parser and access-unit merger both use these Surface readers for sequence and picture parameter sets. They parse the prediction tools, reference-picture lists, tile maps, chroma QP tables, video usability information and hypothetical reference decoder parameters. A replacement becomes visible only after it has parsed successfully. The adapter binds FFmpeg’s record fields, allocator and bit cursor. [Sequence syntax](sps.vive) · [Picture syntax](pps.vive) · [VUI and HRD](vui.vive) · [Slot lifetime](sets.vive) · [Pinned FFmpeg source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/evc_ps.c)

```sh
port=ports/ffmpeg/h26x/evc_parameters
build=/tmp/vive-evc-parameters
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/link/libvive_evc_parameters.a" "$samples/evc/akiyo_cif.evc"
make -C "$build/vive" SAMPLES="$samples" fate-lavf-fate-evc.mp4
```

On M5 Max, 2,863 stock and Surface reads returned the same status, cursor, slot replacements and native record contents. These included 862 invalid reads and 128 allocator refusals. The registered mux test passed. Both builds produced the same 37,354-byte MP4 with the same 300 packet entries from the upstream Akiyo sample.
