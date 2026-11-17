# ADTS and LOAS input

The `aac` demuxer reads ADTS. Its Surface [reader](adts.vive) scores runs of
frame headers, finds sync within the configured probe budget and extracts
packets. It consumes ID3 tags between frames, publishes metadata changes and
releases the temporary packet and dictionaries. At open it checks ID3v1 and
seekable APE tags, restores the file position and sets the AAC stream clock.
FFmpeg supplies AVIO, packet storage and the shared tag decoders.

The `loas` demuxer uses the existing [LOAS probe](../../latm/read/read.vive)
and [stream setup](loas.vive). Its registered packet callback is the shared
[raw demuxer reader](../../../rawformat/demux/packet.vive). The AAC-LATM
parser joins raw input chunks into complete audio frames.

The ADTS reader and AVIO probe reuse the [original Core
work](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3a/ports/ffmpeg/adts/demux).
The current provider also owns stream initialization and the lifetime of
in-band metadata.

Enable `--enable-libvive-aac-containers` and `--enable-libvive-raw-demux` in
the normal FFmpeg build, together with the `aac` and `loas` demuxers. The
check uses FFmpeg, FFprobe, its FATE tools, the AAC and AAC-LATM parsers and
decoders, and the ADTS/LATM muxers.

```sh
python3 ports/ffmpeg/aac/containers/demux/check.py "$STOCK_BUILD" "$CHECKED_BUILD" "$FATE_SAMPLES"
```

The checker compares probe scores, automatic format selection, packet bytes
and timestamps, metadata, failed reads and seek behavior across file and pipe
inputs. It also decodes the original HE-AAC and LATM recordings against
their upstream PCM references.
