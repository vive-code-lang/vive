# Sony Wave64

The registered reader recognizes both halves of the Sony GUIDs. It opens the stream, interprets format and fact chunks, locates the selected audio range, and decodes UTF-16 summary values into libavformat metadata. Seekable and streaming inputs can choose different audio ranges when a file has multiple data chunks. The shared WAV packet reader follows later chunks and preserves their alignment. [Input format](demux/header.vive) · [Chunk reader](demux/dispatch.vive) · [Summary values](demux/summary.vive) · [Packet and seek callbacks](../wav/packet/read.vive)

The registered writer emits a 40-byte prefix and 24-byte chunk headers. It aligns chunks to eight bytes, tracks packet timestamps, and patches data length, file size and the non-PCM fact count in a seekable trailer. On a pipe it retains placeholder sizes as FFmpeg does. [Writer](mux/chunks.vive) · [Packet clock](mux/packet.vive) · [Wire layout](mux/wire.vive)

Enable `--enable-libvive-w64`, `--enable-libvive-w64-mux`, `--enable-libvive-wav-packet` and `--enable-libvive-wav-input`. The WaveFormatEx and PCM providers implement the shared descriptor and audio operations. The public check compares registered callbacks, file and pipe products, holder lifetimes, malformed metadata, short reads and sparse files exceeding 4 GiB.

From the repository root use `STOCK` and `WORK` from the [build guide](../libraries.md#choose-the-build). The checker builds the selected providers and relinks temporary executables using the stock object files.
Set `SAMPLES` to the [FATE sample directory](../upstream/fate/README.md#add-the-official-samples).

```sh
python3 ports/ffmpeg/w64/check.py "$STOCK" "$SAMPLES" --report "$WORK/w64.json"
```

Upstream executable targets are `fate-w64` and `fate-lavf-w64`. The official 16-bit input decodes to 37,502 bytes on both a file and a pipe. Some outputs written to an unseekable pipe keep placeholder chunk sizes and produce empty output when decoded again. The test compares each of those cases with stock. [WaveFormatEx provider](../waveformat/README.md) · [Registered checks](check.py)

Mogball authored the retained Wave64 input and output providers. FFmpeg's Wave64 code is copyright Daniel Verkamp and retains its upstream LGPL terms.
