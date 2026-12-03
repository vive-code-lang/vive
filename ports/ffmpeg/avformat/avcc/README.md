# AVC configuration for media containers

The MOV, Matroska and FLV muxers call `ff_isom_write_avcc` to write AVC configuration. SDP and container muxers also convert avcC records back to Annex B. Surface owns both directions, including FFmpeg’s handling of an already converted configuration, groups of parameter sets, invalid records and allocation-failure cleanup. Its SPS reader extracts the exact fields the container library needs, including separate scaling lists, chroma format and sample aspect ratio. [Configuration](config.vive) · [SPS projection](sps.vive)

The adapter exposes the original AVIO group buffers and the shared format-library functions for NAL-unit framing and RBSP allocation. It passes the declared bit count and the readable padding to the Surface bitreader.

From the Vive root, complete the [source and compiler setup](../../upstream/README.md#prepare-the-source-and-compiler) and keep `ARCHIVE` set to the pinned codeload archive. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
pair=$(mktemp -d)
python3 ports/ffmpeg/avformat/avcc/build.py stock --archive "$ARCHIVE" --out "$pair"
python3 ports/ffmpeg/avformat/avcc/build.py vive --archive "$ARCHIVE" --out "$pair"
python3 ports/ffmpeg/avformat/avcc/check.py "$pair/stock" "$pair/vive" "$SAMPLES/h264/bbc2.sample.h264"
```

On Apple arm64, 1,188 configuration writes, 874 Annex B conversions and 1,194 SPS projections matched stock on return codes, allocation failures, retained output and metadata. The registered MOV muxer produced the same 1,772,172-byte fragmented AVC movie. [Direct probe and muxer comparison](check.py)
