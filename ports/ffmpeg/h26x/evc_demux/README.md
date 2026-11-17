# Raw EVC input

The Surface demuxer recognizes a length-prefixed EVC stream from its parameter sets and pictures. It creates the video stream and feeds NAL units to FFmpeg’s registered frame merger. Its packet loop preserves seekback, short reads, I/O errors, the filter’s retry response and the final drain. FFmpeg owns the stream, AVIO buffers, packets and filter handle. [Demuxer](demux.vive) · [FFmpeg bindings](evc_demux_adapter.h) · [Pinned original](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/evcdec.c)

The registered callbacks matched stock on M5 Max in 1,343 histories. These include seekable and streaming readers, short reads, I/O errors, 1,262 truncated streams, failed stream allocations and positive and negative format probes. Each history compares stream properties, complete packet bytes and AVIO state. A build with the Surface raw demuxer, EVC frame merger and MP4 configuration writer together also passed these histories and the upstream MP4 remux test.

```sh
port=ports/ffmpeg/h26x/evc_demux
build=/tmp/vive-evc-demux
python3 "$port/build.py" stock --archive "$archive" --out "$build"
python3 "$port/build.py" vive --archive "$archive" --out "$build"
python3 "$port/check.py" "$build/stock" "$build/vive" "$samples/evc/akiyo_cif.evc"
make -C "$build/vive" SAMPLES="$samples" fate-lavf-fate-evc.mp4
```
