# Registered Matroska block and packet delivery

The registered Matroska demuxer uses [checked lacing](../lace.vive) to split a Block or SimpleBlock into frames. The `mkv-blocks` package connects the [packet FIFO](../delivery/queue.vive) and [frame buffer ownership](../frames/acquire.vive) to the ordinary AVFormat callers in FFmpeg 8.1.1. The two options compose with the registered EBML readers. [Registration patch](ffmpeg.patch)

A producer allocates an empty queue entry and makes the source packet refcounted. It moves the packet and links the entry only on success. A failed allocation or reference copy leaves the queue and source intact. Reading moves the head packet to the caller. Seeking or closing releases any remaining entries. RealAudio, WebVTT and ordinary packets share the same FIFO.

Ordinary laces retain the Cluster AVBufferRef. A transform such as header stripping or WavPack reconstruction returns separate bytes. Vive adopts them in a padded buffer, or releases them if the native wrap fails or the parser skips the frame. FFmpeg supplies the native allocation, pointer and reference operations. Codec transforms, packet construction, timing, side data, Cluster scheduling and the AVPacket ABI remain in FFmpeg.

The [public comparison](check.py) builds small AVFormat clients against independently configured stock and checked FFmpeg trees. It compares packet payloads, stream metadata, timestamps, flags, side data, buffer spans, shared references, repeated EOF, retained packets after close, and early close with laces queued. Two process-local allocation controls cover failed queue insertion and frame acquisition. The corpus includes SimpleBlocks and BlockGroups, all four lace modes, 256-frame laces, compressed and raw audio, video and WebVTT. A separate RealAudio 28.8 input exercises its eight-packet queue burst and early close after the first packet. A truncated final subpacket checks the native refusal diagnostic.

The fixture builders and native clients come from the historical [block](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf/ports/ffmpeg/matroska/blocks), [delivery](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf/ports/ffmpeg/matroska/delivery), and [frame](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf/ports/ffmpeg/matroska/frames) studies. Those commits retain their measured timings and original receipts. This port uses logical Surface and the current checked lace decoder.

Build FFmpeg and FFprobe with file and pipe protocols, Matroska, PCM S16LE, FLAC, FFV1, rawvideo, SubRip, WebVTT and WavPack for this corpus. Add `--enable-version3 --enable-libvive-mkv-blocks --enable-libvive-mkv-laces --enable-libvive-mkv-ebml` to the checked build after applying the provider patches and building their archives. Run from the repository root.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/blocks/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/packets" --report "$WORK/packets.json"
python3 ports/ffmpeg/matroska/lacing/check.py --stock "$STOCK" --checked "$CHECKED" \
    --report "$WORK/laces.json"
```
