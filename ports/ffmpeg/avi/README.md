# Interleaved AVI and OpenDML

The standalone command reads and writes AVI containing FFV1 v1/v3, MJPEG or planar I420 video and little-endian integer PCM. It preserves the stream format headers, FFV1 initialization bytes, supported stream names, INFO metadata and media packets. It handles ordinary RIFF AVI, subsequent AVIX segments, nested `LIST rec ` records and even-byte chunk alignment. The executable uses Core procedures and POSIX I/O. Registered FFmpeg 8.1.1 and FFprobe provide the independent media and seeking controls. [Reader](reader.c) · [Writer](writer.c) · [Upstream AVI reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/avidec.c) · [Upstream AVI writer](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/avienc.c)

```sh
vive-avi -y -f avi -i input.avi -map 0 -c copy -f avi output.avi
vive-avi -f avi -i pipe:0 -map 0 -c copy -f avi pipe:1
vive-avi -f avi -i input.avi -map 0:v:0 -c copy -f data pipe:1
vive-avi -f avi -i input.avi -map 0:a:0 -c copy -f s24le pipe:1
vive-avi --probe input.avi
vive-avi --probe-raw input.avi
vive-avi --seek-info 0 7 input.avi
vive-avi --seek 0 7 input.avi > selected-packet.bin
```

Ordinary file output patches RIFF sizes, stream lengths, peak chunk sizes and indexes. Nonseekable output writes stock’s open-ended RIFF and `movi` sizes, stream-length placeholders and no trailing seek index. A regular input can supply a video bitrate estimate through its index. Pipe input cannot provide that estimate at header time. The writer matches the input and output combinations separately. Data extraction and pipe remux emit the first complete packet while the input writer remains open. [Command profile](command.c) · [Packet and metadata control](check.py)

## Format and execution boundaries

Core validates RIFF and LIST sizes, stream headers, supported video configuration, audio block alignment, packet lengths, sample clocks and index arithmetic. It reuses the checked WAVEFORMAT reader, FFV1 private-record CRC and libavutil-compatible rational rescaling. It emits chunk headers and index entries and computes the stream lengths, flags and bitrate fields patched by the muxer. The host traverses the checked chunk extents, owns FILE descriptors, buffers and index tables, dispatches borrowed packets, and manages the output lifecycle. [Checked format and clocks](riff.vive) · [Checked indexes and mux fields](index.vive) · [WAVEFORMAT](../wav.vive) · [FFV1 configuration](../matroska/aac_ffv1.vive) · [Time arithmetic and license](../avutil/time/time.vive)

Packets carry the physical payload offset and a stream-local sample or frame clock. PCM packets follow the registered demuxer’s splitting rule. The ordinary probe matches the filled PTS, DTS, duration, size, position and key flag. `--probe-raw` matches FFprobe’s `-fflags +nofillin` packet fields. The native AVI reader supplies DTS, and those raw records omit PTS and duration. [Projection](probe.c)

An index pass walks RIFF headers and seeks over media payloads. It checks each index reference against a physical packet’s header, stream tag and size. It validates each OpenDML master reference against a leaf’s offset, span, stream and duration. It then builds per-stream key tables. A subsequent seek uses binary search, seeks the file descriptor to the chosen payload and reads just that packet. `--seek` takes a stream-local timestamp and returns the indexed key packet at or before it. `--seek-us` converts microseconds to the track’s time base. The initial catalog uses space proportional to the number of packets. Streams without a usable index and input pipes refuse indexed seeks. [Public API](avi.h)

The default mux rollover is 1 GiB per RIFF. Multi-segment output uses per-stream `indx` masters, `ix##` leaves, and an `idx1` for the first RIFF. `-metadata_header_padding` sets the same four-byte-aligned JUNK padding as FFmpeg. The extra `-avi_segment_bytes` option permits compact multisegment fixtures. The writer reserves 256 master entries per stream and refuses further segments once that capacity is exhausted.

The CLI supports explicit AVI-to-AVI stream copy and extracting the first video or audio stream to data or matching raw PCM. For remux, `-map 0` keeps all streams in their input order. The media tested here have zero or one video and zero or one audio stream, with at least one track. MPEG-4, DV, subtitles, palette-changing video, arbitrary codec configurations, noninterleaved media scheduling and shared-library registration are outside this profile.

## Qualification on macOS arm64

Ordinary and ASan/UBSan builds passed the same seven authentic FFmpeg-generated media profiles. Together they contain 373 packets and 1,433,034 payload bytes. Every seekable and pipe copy matched the corresponding stock bytes. Both tools’ encoded-track extraction matched, and stock decoded the source and remux to 2,372,064 identical picture and sample bytes across the suite. The corpus includes FFV1 v1 and v3, fractional video clocks, audio-first ordering, stereo 24-bit PCM, an audio-only file, a video-only file, MJPEG and raw planar video. [Recorded fields and counts](macos-qualification.json)

Thirty-six backward seeks matched the exact packet bytes returned by stock `av_seek_frame`. The controls cover ordinary relative `idx1`, compact OpenDML, an OpenDML-only file with its entire legacy index disabled, and a real 1 GiB rollover. A separate `LIST rec ` fixture with an odd padded ancillary chunk matched stock for all 24 absolute-offset index entries.

The unmodified registered AVI muxer wrote a 1,073,765,136-byte two-segment file using its normal 1 GiB limit. Its custom seekable AVIO sink leaves all-zero blocks sparse. The checked writer, using the same public header padding, produced identical bytes across the complete logical file. In the standalone run, stock and checked outputs allocated 16,846,848 and 16,801,792 bytes.
The public command run produced the same logical bytes and allocated 106,496 and 57,344 bytes, respectively. Each had one legacy index, two masters and four leaves. The checked index scan read zero media payload bytes. Piping the stock file through each reader returned all 24 packets at matching offsets and clocks. FFmpeg logged that it would skip the oversized JUNK header and continued successfully. [Public libavformat oracle](stock_oracle.c) · [Standalone results](macos-qualification.json) · [Public command results](macos-public.json)

Twenty-four malformed files exercise physical truncation, parent extents, odd pads, stream IDs, FFV1 configuration, nested metadata and index offsets, sizes, durations and key disagreement. On a stream that ended inside the second video packet, the extractor returned exactly the first complete 1,174-byte packet and exited with an error. The input hardlink remained intact on a refused alias. Actual named FIFO input and output matched stock. Closing the output caused the mux to exit while the input writer was still open. The checker intentionally applies physical and index validation where FFmpeg can attempt recovery.

## Reproduce

Set `CORE` to a built Core tree and `STOCK` to a configured FFmpeg 8.1.1 build containing the registered commands and its static libavformat, libavcodec and libavutil dependencies. Run from the repository root. The M5 used Core compiler/runtime `07ba3363cd5da14675a82a273c0977d19c17fa09`, Apple clang 21.0.0, and FFmpeg release `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The sparse fixture needs a filesystem that permits a 1 GiB logical file. [Stock build record](../results/io/image2/macos-build.json) · [Build and run commands](macos-run.json)

```sh
BASE=.research-cache/ffmpeg/avi-port
for arm in final final-san; do
    san=
    if [ "$arm" = final-san ]; then san=--sanitize; fi
    python3 ports/ffmpeg/avi/build.py --native-c "$CORE/.lake/build/bin/nativeC" \
        --runtime "$CORE/runtime" --out "$BASE/$arm" $san
    python3 ports/ffmpeg/avi/check.py --stock-build "$STOCK" --app "$BASE/$arm/vive-avi" \
        --work "$BASE/$arm-check" --report "$BASE/$arm-check.json"
done
```

The product links `reader.c`, `writer.c`, `command.c` and the Core exports listed in `build.py`. The command hooks are `vive_avi_requested` and `vive_avi_command`. The independent executable probe and libavformat oracle are qualification tools. The implementation author inspected stock source and tested iteratively. File token counts distinguish the new checked code, native adapter and qualification code, and exclude reused modules. [Source counts](source-cost.json) · [Build](build.py)

For a combined `vive-ffmpeg` build, pass `--cli /path/to/vive-ffmpeg` to the same checker and keep the standalone `vive-avi` as `--app`. The dispatcher then executes every FFmpeg-style command, including malformed inputs, while the standalone binary supplies the explicit probe and indexed-seek queries.

The combined Mac build from `390be08d` plus its central AVI hooks ran this matrix successfully. Its recorded media, index, refusal and streaming observations matched the standalone record, including the full OpenDML byte comparison. [Public command receipt](macos-public.json)
