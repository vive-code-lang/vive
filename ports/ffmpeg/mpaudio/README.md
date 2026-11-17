# MPEG audio

FFmpeg 8.1.1 can use Vive in its registered `mp3` and `mp3float` decoders. The common Layer III path uses checked header, side-information, scalefactor, signed Huffman, exponent and spectral-reordering procedures. The fixed decoder also uses checked requantization, joint stereo, IMDCT and synthesis through PCM publication. The registered float decoder uses checked binary32 requantization, joint stereo, antialiasing, hybrid IMDCT, DCT32 and synthesis windows. The `mp3adu`, `mp3adufloat`, `mp3on4` and `mp3on4float` registrations use `adu/transport.vive` for MPEG-4 configuration, independent channel histories, output placement and recovery after bad member data. FFmpeg supplies packet and AVFrame ownership, CRC policy, reservoir management, public timing and Layer I/II reconstruction. See the [registered decoder guide](registered.md) and [float DSP profile](float/README.md) for the build and qualification commands.

`frame.vive` returns physical frame size and twelve little-endian 32-bit fields in 48 bytes. They are layer, rate in Hz, bitrate in bit/s, samples per channel, channels, rate index, low-sampling-frequency flag, mode, mode extension, CRC presence, version (1/2/25), and padding. `side_info.vive` returns the first main-data byte, the reservoir backstep, and 32 bytes per granule/channel in granule-major order. The standalone `mp3_side_info` checks every row before publishing any output. `mp3_side_fields` takes separately restored header fields for ADU and MPEG-4 packets. It reports completed rows and the exact bit position of an invalid `big_values` or switched-block field to the registered decoder. The registered adapter preserves FFmpeg’s padded-decoder behavior on a packet that ends before its side information is present.

`packet/regular.vive` implements the registered ordinary decoder packet boundary. It skips zero padding, discards terminal ID3 tags, applies the public header, and feeds at most one declared frame to the decoder. A damaged frame inside a larger packet can be consumed independently. Hosts publish sample counts and channel layouts through the AVFrame API.

`packet.vive` reads physical packet boundaries at the start of a stream or immediately after the preceding packet. It recognizes ID3v2.2–2.4 and terminal ID3v1, including the v2.4 footer. `stream.c` performs file or pipe I/O. It uses a fixed-size packet buffer and discards large tags incrementally. Each pull returns a borrowed packet until the next pull. Free-format, unsynchronized input and malformed metadata refuse. The optional `allow_short_audio` policy exposes the available bytes of a terminal short frame. The default requires complete audio frames. Stock libavformat removes an encoder’s Xing/Info frame from the logical packet stream. The physical reader returns those bytes intact.

The framing check covers 3,240 distinct valid headers and all nine rate indices across 144 Layer III side layouts. File/pipe checks replay 15 authentic inputs and match the stock oracle at every physical offset after accounting for seven Xing/Info frames. ISO `compl.bit` ends with 23 of 192 declared bytes. Its complete mono side fits, and the registered stock and Vive decoders both produce 1,152 samples from that packet. A separate held-open pipe delivers a full 417-byte first packet before EOF and refuses a short second packet after the writer closes. [Framing results](results/framing.json)

```sh
python3 ports/ffmpeg/mpaudio/build.py --mode both --native-c "$NATIVE_C" --out "$BUILDS"
python3 ports/ffmpeg/mpaudio/frame_check.py --native "$NATIVE_C" --out "$WORK/framing"
python3 ports/ffmpeg/mpaudio/packet_check.py --native "$NATIVE_C" --out "$WORK/packets" \
  --ffprobe "$BUILDS/stock/ffprobe" --samples "$SAMPLES"
python3 ports/ffmpeg/mpaudio/packet_check.py --native "$NATIVE_C" --out "$WORK/packets-asan" \
  --ffprobe "$BUILDS/stock/ffprobe" --samples "$SAMPLES" --sanitize
```

The upstream source is FFmpeg `n8.1.1`, commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Derived scalefactor band tables, spectral constants and patch context retain their upstream LGPL-2.1-or-later notices. [FFmpeg source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec) · [Upstream license](../upstream/licenses/COPYING.LGPLv2.1)
