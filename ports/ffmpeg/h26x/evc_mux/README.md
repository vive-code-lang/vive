# EVC configuration for MP4

The MP4 muxer uses Surface to read EVC SPS fields and build the configuration record for its sample entry. It keeps NAL units in the input buffer and writes SPS, PPS, APS and SEI arrays in wire order. Already formatted records pass through. FFmpeg supplies AVIO, temporary pointer and length arrays, and the trace callback. [Record writer](record.vive) · [SPS syntax](sps.vive) · [FFmpeg 8.1.1 source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/evc.c)

On M5 Max, the Surface and stock writers produced the same 37,354-byte MP4 from the upstream `evc/akiyo_cif.evc` sample. All 300 packet entries matched. Both builds passed `fate-lavf-fate-evc.mp4`. The direct control compared 2,162 configurations, including 401 invalid inputs, 80 allocator errors and 34,929 trace calls. It also compares AVIO errors and bytes on short or refused writes.

```sh
port=ports/ffmpeg/h26x/evc_mux
build=/tmp/vive-evc-mux
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" "$samples/evc/akiyo_cif.evc"
make -C "$build/vive" SAMPLES="$samples" fate-lavf-fate-evc.mp4
```
