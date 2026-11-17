# Raw FLAC containers

With `--enable-libvive-flac-format`, FFmpeg’s registered raw FLAC muxer and demuxer call Surface. The muxer chooses the audio stream, queues audio while pictures are outstanding, writes metadata in stream order, and patches STREAMINFO on seekable output. The demuxer probes framed and headerless input, reads metadata and chapters, translates seek-table entries, and uses the raw packet reader. The shared FLAC picture reader and the STREAMINFO helpers used by Matroska also call Surface.

FFmpeg owns AVFormatContext, dictionaries, packet buffers and AVIO. Vorbis comments, ReplayGain, base64 and raw packet reads use their respective library services. The codec and its compressed frame representation live in the separate FLAC encoder and decoder.

## Compare with stock FFmpeg

The combined build discovers this provider in `upstream/packages/flac_format.py`. For a focused comparison, reuse the configured stock FFmpeg 8.1.1 build from `upstream/media_build.py`. The following commands rebuild the four affected libavformat objects, verify their imports, and relink the original command-line tools.

```sh
python3 ports/ffmpeg/flac/format/build.py --stock "$STOCK" --out "$CHECKED"
python3 ports/ffmpeg/flac/format/check.py "$STOCK" "$CHECKED" --out "$SCRATCH/mux"
python3 ports/ffmpeg/flac/format/demux_check.py --stock "$STOCK" --checked "$CHECKED"
```

The mux comparison checks complete file and pipe output, metadata padding, channel-layout tags, headerless output and final sample counts. The demux comparison checks public packet and stream reports, decoded PCM and error returns on malformed metadata. `picture_check.py` additionally drives the public muxer with queued packets, missing or invalid attachments and duplicate icons.
