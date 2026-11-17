# Raw elementary-stream demuxing

Forty FFmpeg 8.1.1 input formats use at least one of these shared callbacks. The checked reader allocates and fills an AVPacket, records its stream and position, shrinks a short read, and releases the packet on AVIO failure. The header worker sets raw parsing and clocks for audio, video, subtitle and data streams. Codec-specific packet framing and header extensions remain in their respective format packages. [Packet reader](packet.vive) · [Stream fields](stream.vive) · [AVIO adapter](raw_demux_native.h)

The MJPEG demuxer counts complete frames and invalid marker transitions, handles JPEG-LS start-of-frame, and recognizes multipart Content-Type near the start of the stream. It shares its marker transition function with the still-image probe. [MJPEG scoring](mjpeg.vive) · [JPEG markers](../../jpeg_probe_markers.vive)

Enable `--enable-libvive-raw-demux` in the combined build. To run the independent public API and media comparisons, pass a configured default FFmpeg 8.1.1 stock build and FATE's sample directory.

```sh
python3 ports/ffmpeg/rawformat/demux/check.py /path/to/stock /path/to/fate-suite
```

The test builds the registered rawdec object with the original platform flags. It compares packet bytes, timestamps, short and failed reads, file/pipe behavior, decoded audio/video and DVB subtitle bitmaps. It also compares the three competing JPEG probe scores and the public winner on 3,975 inputs. Two isolated clients instrument the generated C with ASan and UBSan. Supply `--sanitizer-cc gcc` if the stock compiler lacks its sanitizer runtime.

The original registered packet and stream work was authored by Mogball at `4e9d1511b`. The pinned FFmpeg callbacks retain their upstream LGPL terms.
