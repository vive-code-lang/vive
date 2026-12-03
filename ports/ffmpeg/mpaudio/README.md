# MPEG audio

FFmpeg 8.1.1 registers the Surface implementation through its existing codec, parser and format APIs. The decoder covers Layers I, II and III in fixed and floating point, ordinary MP3 packets, independent MP3 ADUs, grouped MPEG-4 audio, and CRI AHX. The built-in Layer II encoders are `mp2` and `mp2fixed`. The optional `libmp3lame`, `libshine` and `libtwolame` encoders use the same configured vendor libraries as stock FFmpeg.

## Check packet framing

Run from the repository root with the pinned Core toolchain. The first probe exports the header and side-information readers, then checks their fields and refusal behavior against generated inputs. It prints accepted and refused counts for each reader. [Core setup](../../../core/README.md#try-it) · [Framing probe](frame_check.py)

```sh
(cd core && lake build nativeC)
WORK=$(mktemp -d)
NATIVE_C="$PWD/core/.lake/build/bin/nativeC"
python3 ports/ffmpeg/mpaudio/frame_check.py --native "$NATIVE_C" --out "$WORK/framing"
```

To compare packets from files and pipes, set `ARCHIVE` to the pinned FFmpeg source archive and `SAMPLES` to the FATE sample tree. Build the paired products and give the packet reader the stock `ffprobe` executable. Add `--sanitize` to the packet check to instrument the reader. For an optional vendor encoder, pass its configure flags to the builder, for example `--configure-arg=--enable-libmp3lame --configure-arg=--enable-encoder=libmp3lame`. [Source setup](../upstream/README.md#prepare-the-source-and-compiler)

```sh
BUILDS="$WORK/builds"
python3 ports/ffmpeg/mpaudio/build.py --mode both --native-c "$NATIVE_C" \
  --archive "$ARCHIVE" --out "$BUILDS"
python3 ports/ffmpeg/mpaudio/packet_check.py --native "$NATIVE_C" --out "$WORK/packets" \
  --ffprobe "$BUILDS/stock/ffprobe" --samples "$SAMPLES"
python3 ports/ffmpeg/mpaudio/reader_check.py --stock "$BUILDS/stock" --work "$WORK/readers" --sanitize
```

For decoded audio, follow the fixed or floating-point decoder guide. The synthesis and Layer II guides describe the probes for the registered DSP and encoder. [Fixed MP3 command](fixed_command.md) · [Floating-point DSP](float/README.md) · [Synthesis](synth_dsp/README.md) · [Layer II encoder](encoder/) · [Layer III qualification history](registered.md)

## Follow the registered path

| Source | Responsibility |
| --- | --- |
| `parser/`, `demux/`, `mux/` | Buffer frames, read and seek MP2/MP3 streams, and write MP3 packets, metadata, VBR tags and seek tables. |
| `packet/`, `adu/`, `decoder/` | Admit packets, maintain channel histories for grouped streams, allocate output frames and schedule each layer. |
| `layers/`, `history/`, `entropy/` | Reconstruct Layer I/II samples and manage the Layer III reservoir, Huffman cursor, granule errors and concealment. |
| `tables/`, `windows/`, `float/`, `synth_dsp/` | Build numerical tables, process spectral data and synthesize PCM. Musepack and QDM2 share the public synthesis callbacks. |
| `encoder/`, `external/` | Allocate and encode Layer II packets or adapt external encoders to FFmpeg's frame, packet and timestamp APIs. |

The protected-frame checksum shares its CRC-16 polynomial worker with FLAC and appends MPEG’s partial field. FFmpeg supplies packet and AVFrame storage, AVIO and caller-installed DSP callbacks. The generic timestamp queue and the CRI container have separate providers. [Audio queue](../avcodec/audio_queue/README.md) · [CRI ADX/AHX](../avformat/adx/README.md) · [Public synthesis measurements](synth_dsp/README.md) · [Float DSP](float/README.md)

`frame.vive` returns physical frame size and twelve little-endian 32-bit fields in 48 bytes. They are layer, rate in Hz, bitrate in bit/s, samples per channel, channels, rate index, low-sampling-frequency flag, mode, mode extension, CRC presence, version (1/2/25), and padding. `side_info.vive` returns the first main-data byte, the reservoir backstep, and 32 bytes per granule/channel in granule-major order. The standalone `mp3_side_info` checks every row before publishing any output. `mp3_side_fields` takes separately restored header fields for ADU and MPEG-4 packets. It reports completed rows and the exact bit position of an invalid `big_values` or switched-block field to the registered decoder. On short packets the registered bit reader consumes FFmpeg’s actual backing bytes, then clamps its position after each side field, scalefactor or Huffman codebook step. This preserves nonzero borrowed padding, repeated reads at the limit, and exact error/rewind positions.

`demux/` probes raw MPEG audio, reads packets, indexes the first pair of matching headers and resynchronizes timestamp seeks. Its checked tag reader handles Xing/Info/VBRI sizes, the seek table, gapless delay, and CRC-gated ReplayGain and encoder metadata.

In FFmpeg’s optional GPL build (`build.py --gpl`), the CRI AHX parser recognizes recurring four-byte markers across input fragments. The registered `ahx` decoder uses Layer II float synthesis and honors the container’s own playback rate.

`packet/regular.vive` implements the registered ordinary decoder packet boundary. It skips zero padding, discards terminal ID3 tags, applies the public header, and feeds at most one declared frame to the decoder. A damaged frame inside a larger packet can be consumed independently. Hosts publish sample counts and channel layouts through the AVFrame API.

`packet.vive` reads physical packet boundaries at the start of a stream or immediately after the preceding packet. It recognizes ID3v2.2–2.4 and terminal ID3v1, including the v2.4 footer. `stream.c` performs file or pipe I/O. It uses a fixed-size packet buffer and discards large tags incrementally. Each pull returns a borrowed packet until the next pull. Free-format, unsynchronized input and malformed metadata refuse. The optional `allow_short_audio` policy exposes the available bytes of a terminal short frame. The default requires complete audio frames. Stock libavformat removes an encoder’s Xing/Info frame from the logical packet stream. The physical reader returns those bytes intact.

The framing check covers 3,240 distinct valid headers and all nine rate indices across 144 Layer III side layouts. File/pipe checks replay 15 authentic inputs and match the stock oracle at every physical offset after accounting for seven Xing/Info frames. ISO `compl.bit` ends with 23 of 192 declared bytes. Its complete mono side fits, and the registered stock and Vive decoders both produce 1,152 samples from that packet. A separate held-open pipe delivers a full 417-byte first packet before EOF and refuses a short second packet after the writer closes. [Framing results](results/framing.json)

The upstream source is FFmpeg `n8.1.1`, commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Derived scalefactor band tables, spectral constants and patch context retain their upstream LGPL-2.1-or-later notices. [FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec) · [Upstream license](../upstream/licenses/COPYING.LGPLv2.1)
