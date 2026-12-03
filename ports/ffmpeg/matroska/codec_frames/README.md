# Matroska codec packet reconstruction

The Matroska demuxer stores some codecs differently from their standalone
packet format. With `--enable-libvive-mkv-codec-frames`, Surface reconstructs
each packet before FFmpeg hands it to the decoder.

- WavPack puts the complete byte count, track version, checksum and sample
  count into each output block. A ProRes sample gets the network-order size
  and `icpf` prefix when its container omits them. [Binary packet writers](rebuild.vive)
- WebVTT separates the cue ID and settings into packet side data, accepts LF
  and CRLF separators, and removes trailing line breaks from the cue text.
  [Subtitle fields](subtitle.vive)
- RealAudio 28.8, SIPR, Cook and ATRAC3 collect and interleave subpackets into
  a complete group. The first emitted packet retains the buffered timestamp.
  [RealAudio groups](realaudio.vive) · [Shared SIPR reorderer](../../realmedia/sipr/)

FFmpeg allocates and queues native packets. A partial WavPack reconstruction
releases its temporary storage on failure. A refused RealAudio output
allocation keeps the undelivered subpacket count and timestamp available for
the next call.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/codec_frames/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/packet-formats" --report "$WORK/packet-formats.json"
```

The public test covers complete and damaged packets on files and pipes. The
upstream Matroska and SIPR FATE targets exercise the original media samples.
