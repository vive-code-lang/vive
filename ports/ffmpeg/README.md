# FFmpeg in Vive

This port uses FFmpeg 8.1.1 as an executable compatibility target for Vive. Checked `.vive` procedures implement the codec and container profiles below. The standalone command uses C for options, file and pipe I/O, and the native buffer boundary. Optional upstream builds run checked code in registered FFmpeg callbacks, with the original FFmpeg build as the control. The stock source revision is `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Upstream source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) · [Component inventory](results/inventory.json)

The [combined qualification](checkpoints/2026-11-18/combined-988.md) reports software FATE results on M5 and Xeon, focused codec comparisons, native runtime, and the remaining upstream C function bodies.

## Find a command or component

Start with the command path, then follow its component guide for the admitted formats and tested cases:

- `vive-ffmpeg`: [standalone audio and image commands](#build-and-run), [remux](remux/README.md), [video transcode](transcode/README.md), and [APNG commands](apng/CLI.md).
- `vive-ffprobe`: [stream, packet and format probing](probe/README.md).
- `vive-ffplay`: [audio and video playback](play/README.md).
- Patched upstream `ffmpeg`, `ffprobe` and `ffplay`: [option processing](fftools/README.md), [combined release build](upstream/media.md), and [individual registered integrations](upstream/README.md#integration-guides).
- Overall coverage and unfinished work: [porting status](PORTING.md) and the dated [registration inventory](results/inventory.md).


| Implemented path | Supported inputs and outputs | Compatibility checks |
|---|---|---|
| [Built-in Vorbis I](vorbis/README.md) | Registered Surface encoder, decoder, shared DSP and packet duration parser | Matched stock on 21 decoded streams and seven encoded outputs. All 26 Vorbis FATE tests passed on M5 and Xeon. |
| G.711 A-law and μ-law | Packed S16LE PCM to either law and back, mono or stereo | Both full sample domains, files/pipes, actual FFmpeg codec callbacks and upstream FATE |
| RIFF/WAVE | Checked RIFF, RF64, BW64 and RIFX readers and writers distinguish stored bytes from complete decoded samples. | Stock file and pipe reads, finite/unknown sizes, odd pads and actual 64-bit AVIO boundaries. [WAVE comparison](wave/wide.md) |
| Streaming WAVE | PCM16 from FFmpeg’s nonseekable WAVE muxer to PCM, either G.711 law or FLAC. The RIFF and data chunks may have unknown lengths. | All four outputs produced 4,096 stereo samples before input EOF. Finite streams preserve the next reader’s bytes. [Streaming commands and failures](wave/README.md#streaming-input) |
| QOI v1 | Standalone RGBA images and upstream RGB24/RGBA frames with padding or negative row stride | All six opcode families, all 13 FATE frames, file and pipe FATE, live callback and allocation-refusal checks |
| IMA ADPCM WAV | Four-bit mono/stereo decoding into interleaved PCM or native FFmpeg S16P planes | 2,878 blocks against stock, all step indices and nibbles, partial final blocks, five FATE cases on each build |
| YUV4MPEG2 | Progressive 8-bit 4:2:0 streams, odd dimensions, rational rates and frame tags | 83 standalone frames, upstream packet timestamps and seek, two FATE targets, signed frame strides and both wrapped-frame and packet mux paths |
| Native FLAC | 4–32-bit decode and 8/16/24/32-bit encode, one to eight channels, all four stereo assignments. The reader retains frame state across fragments. | Registered encoders and decoders passed 13 upstream FATE targets each. Standalone passed 77 fragmentation schedules and allocation failure tests, including a full frame emitted before EOF. [Decoder](flac_decode.md) · [Encoder](flac_output.md) · [Streaming](flac_stream.md) |
| Linear PCM | 25 signed, unsigned, float-bit and planar layouts in each registered direction. | 404,751 sample lanes per direction, checked refusal and an independently observable source mutation. The earlier S24BE test covered all 16,777,216 wire values. [PCM](pcm/) |
| Fixed-point audio volume | Signed 16-bit packed or planar AVFrames in the upstream filter graph | Every S16 input at 17 gain settings, frame sharing, FATE, and shims that refuse before output publication |
| AVC and HEVC packet parsing | Detect raw input, split Annex B and length-prefixed NAL units, remove emulation-prevention bytes, and read parameter sets and slice metadata. | [Raw format probes](h26x/raw_probe/) · [Packet extraction](h264_nal.md) · [AVC parser](h26x/avc_parser/) · [HEVC parser](h26x/hevc_parser/) |
| AVC and HEVC software decoding | FFmpeg’s registered decoders use Surface for picture setup, entropy decoding, prediction, reconstruction, filtering and output. | The source audits identify the checked work, native interfaces, decoded conformance cases and untested paths. [AVC coverage](h26x/AVC_COVERAGE.md) · [HEVC coverage](h26x/HEVC_COVERAGE.md) |
| VVC software decoding | Parse H.266 syntax, decode coding trees, predict and reconstruct pictures, and schedule filtering and output. | The combined runner reports the checked callers in the configured build. [Decoder architecture and source coverage](h26x/VVC_COVERAGE.md) |
| PNG and APNG rows | All five scanline filters, packed and 16-bit pixels, ordinary and in-place Adam7 passes. FFmpeg and zlib handle chunks, inflation and compositing. | 41 known-pixel files, 39 FATE frames and 1,024 traced checked calls. Invalid-filter handling and refused writes were exercised in the registered decoder. |
| Standalone PNG and APNG | Decode static PNG in all legal layouts. Encode ten raw layouts with six filter selections and Adam7. The APNG module handles declared frame clocks, blending and disposal. | 143 generated decode cases and all 39 FATE PNGs. Static encoding matched 208 stock files byte-for-byte. Animated decoding and re-encoding matched 228 FATE frames. [PNG input](png_file.md) · [PNG output](png_encode.md) · [APNG](apng/) |
| QuickTime Animation | Keyframes, deltas and duplicates across the registered decoder depths and four encoder formats, with checked previous-frame ownership. | Seven official movies and 424 frames decoded identically. All 200 encoded packets matched stock. Allocation failure left the previous frame available on retry. [Decoder](results/qtrle/) · [Encoder](upstream/qtrle_encode.md) |
| Netpbm and JPEG | The public command handles raw/text P1–P7 files and streamed P1–P6. JPEG handles sequential and progressive files, 12-bit samples and default Huffman tables. | Netpbm produced frames on a still-open pipe. JPEG matched 40 arm64 fixtures and the 29-image x86 replay at the applicable pin. [Netpbm](pnm/) · [JPEG](mjpeg/) |
| Matroska and ffprobe | Checked demux for MPEG-4, AVC, PCM and FLAC, mux for MPEG-4/PCM, and a standalone probe for selected WAVE/Matroska stream, packet and format fields. | All-track packet copies, independent decoder readback, per-track duration, and 396 stock probe comparisons across 22 files. [Demux](matroska/) · [Mux](mkv_mux/) · [Probe](probe/) |

## Build and run

Use the toolchain in `core/lean-toolchain`. From the Vive repository root:

```sh
(cd core && lake build vive nativeC)
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/build.py
app=.research-cache/ffmpeg/vive/vive-ffmpeg
"$app" -f wav -i input.wav -f mulaw output.ul
"$app" -f mulaw -ar 8000 -ac 1 -i output.ul -f wav restored.wav
"$app" -f rawvideo -pix_fmt rgba -video_size 256x128 -i frame.rgba -c:v qoi -f image2pipe frame.qoi
"$app" -f image2pipe -i frame.qoi -pix_fmt rgba -f rawvideo restored.rgba
"$app" -f image2pipe -c:v png -i image.png -pix_fmt rgba -f rawvideo image.rgba
"$app" -f flac -i album.flac -f wav restored.wav
"$app" -f s16le -ar 48000 -ac 2 -i stereo.pcm -f flac album.flac
"$app" -f yuv4mpegpipe -i frames.y4m -f rawvideo frames.yuv
"$app" -f s24be -ac 2 -i stereo.s24be -f s32le stereo.s32le
```

`-` selects stdin or stdout. Raw audio, YUV4MPEG2, streamed Netpbm and native FLAC can publish complete frames while the producer is still open. The WAVE reader handles unknown lengths and can stage audio that precedes its format chunk. FLAC-to-WAVE defers output until a clean end so the header reflects the actual sample count. Seekable FLAC output records sample counts, frame sizes and the PCM MD5. Pipes use the format’s unknown totals and digest. Raw `-ar` and `-ac` describe input. [FLAC files and pipes](flac_output.md) · [FLAC input](flac_stream.md) · [Streaming WAVE](wave/README.md#streaming-input)

## Check the port

For QOI, use `make test-ffmpeg-unit` for the packet oracle, `make test-ffmpeg-bindings` for the Vive exports and `make test-ffmpeg-upstream` for the registered callbacks. The upstream target accepts the two build directories through `FFMPEG_TEST_ARGS`.

```sh
python3 ports/ffmpeg/check.py --fate
python3 ports/ffmpeg/qoi_check.py
python3 ports/ffmpeg/adpcm_check.py --sanitize
python3 ports/ffmpeg/adpcm_wav_checks.py --vive .research-cache/ffmpeg/vive/vive-ffmpeg
python3 ports/ffmpeg/y4m_check.py
python3 ports/ffmpeg/flac_check.py --reference .research-cache/ffmpeg/build/ffmpeg --cli .research-cache/ffmpeg/vive/vive-ffmpeg
python3 ports/ffmpeg/flac_cli_check.py
python3 ports/ffmpeg/upstream/build.py
python3 ports/ffmpeg/upstream/build.py --vive-lib .research-cache/ffmpeg/vive/libvive_g711.a
python3 ports/ffmpeg/upstream/check.py --fate
python3 ports/ffmpeg/upstream/qoi_build.py --mode stock
python3 ports/ffmpeg/upstream/qoi_build.py --mode vive
python3 ports/ffmpeg/upstream/qoi_upstream_check.py
```

The audio suite enumerates every signed 16-bit input to each G.711 encoder and every possible codeword to each decoder. The WAV tests compare exact audio, format and framing, and check the complete header where upstream's bit-exact command emits one. Reference outcomes on malformed inputs are recorded separately because FFmpeg sometimes recovers from files the Vive parser explicitly refuses. QOI encoding is tested by comparing decoded pixels in both directions. The 13 FATE images also produced identical compressed packets. [G.711 substitution](upstream/README.md) · [QOI substitution](upstream/QOI.md)

The upstream checks exercise the registered FFmpeg callback interfaces. Their reports include failure injection and fallback behavior for inputs outside each checked profile. [IMA WAV](upstream/ima.md) · [YUV4MPEG2](upstream/y4m.md) · [FLAC](upstream/flac.md) · [PCM24](upstream/pcm24.md) · [Fixed-point volume](results/mac-volume-signed/) · [H.264/HEVC extraction](h264_nal.md) · [H.264 inverse transform](upstream/h264_idct.md)

The multi-component build installs these optional substitutions in one FFmpeg executable. Its end-to-end checks compare complete files and decoded media in both writer/reader directions. [Build and reproduce](upstream/media.md)

In a two-stream MOV test, stock and hybrid FFmpeg produced the same file. `vive-ffmpeg` recovered 13 PNG frames and encoded the audio to FLAC through a pipe; `vive-ffprobe` reproduced the 26 MOV packet records and the FLAC timeline. [Command-level reproduction and results](results/commands/)

A separate `vive-ffprobe` command runs a checked packet loop over libavformat. It lists six packet fields as JSON, supports a numeric stream filter and a matching-packet limit, and reads files or stdin. It reuses one packet shell while scanning. Thirteen stock comparisons and eleven failure paths exercised the native handle lifetimes. [Build, commands and packet benchmarks](packet_probe/README.md)

Link the optional `vive-ffmpeg` client to the pinned FFmpeg libraries to decode an automatically detected video input to raw RGB24 or YUV420P. Vive selects the first video stream, retries pending packets and drains delayed decoder frames. With `-vf hflip`, checked row code reverses each visible row, including subsampled chroma and bottom-up frames. [Build and examples](transcode/README.md)

For native RGB24 input, `-c:v qoi -f image2pipe` emits one independently decodable QOI image per displayed frame through the checked encoder. The filter and encoder can run together, including on a live pipe. The command keeps the first frame's dimensions and transfer flag. [Supported encoding profile and packet publication](transcode/README.md)

The same program accepts `-copyts -i input.mov -map 0:v:0 -map '0:a:0?' -c copy -f matroska output.mkv`. Vive owns the packet and writer state transitions, including the case where the muxer takes a packet and then returns an error. [Command profile and timestamp evidence](remux/)

For progressive YUV420P Y4M input, `-c:v mpeg4 -bf 2 -g 12 -q:v 3 -f matroska` runs the buffered encoder loop in Vive. Checked resource states enforce which frame can be retried, when to flush the codec and when an encoded packet has been consumed. MPEG-4 compression and the Matroska writer use FFmpeg. [Command, ownership and failure behavior](encode/)

With `-f matroska` input, Vive can also re-encode fixed-size, zero-origin CFR MPEG-4 video in a single process. The checked driver retains refused packets and frames until the codec accepts them. Add `--parallel-recode` at build time to overlap decoding and encoding while transferring the original frame and all three pixel buffers. [Supported profile and command](recode/) · [Serial verification on two hosts](results/recode/checked/) · [Two-worker checks and timing](results/recode/parallel/)

When this command maps both MPEG-4 video and mono 48 kHz signed 16-bit PCM, the Matroska writer runs in Vive. The same packets can be read by the separate Vive demuxer or by stock FFmpeg. [Muxer and replay](mkv_mux/) · [Demuxer](matroska/)

The checked FLAC encoder and the PNG and APNG scanline decoders also have dedicated build, fault-injection and compatibility suites. [FLAC encoder](upstream/flac_encode.md) · [PNG scanlines](upstream/png.md)

## Language work

`bytes` and `mutbytes` let ordinary Vive procedures read packed host input and write caller-owned output without allocation. `bytes.store` checks both offset and byte value. The wrapper rejects overlapping writable ranges and preserves its scalar result on failure. General little-endian helpers live in `core/std/byte_io.vive`, shared by the PCM and RIFF code. These are executable reference and native checks; the whole port has no end-to-end formal correspondence theorem. [Borrowed byte views](../../core/bench/byte-views/README.md)

Whole-command timing measures startup, file I/O, demux, codec and mux. The in-process comparison measures the same FFmpeg `AVCodec` APIs in stock and substituted builds. The standalone executable handles a smaller CLI profile, so its elapsed time cannot be used as the codec speed ratio. `source_cost.py` counts actual source tokens with two named encodings. Source size and the cost to an agent of writing or repairing a change are separate quantities. [Process measurements](results/)

See the [language and measurement notes](language.md) for the source, performance and usability changes the port drove.

## Remaining coverage

The dated source inventory contains 607 decoders, 275 encoders, 366 demuxers, 184 muxers and 593 filters. Each checked profile above covers specific formats and execution paths. Full H.264 video, multiplexed containers, the general CLI, network protocols, devices and hardware acceleration still require independent porting and validation. [Porting sequence and acceptance workloads](PORTING.md)

The optional `--native-providers` build flag selects the standard library’s IEEE CRC32 provider for PNG and APNG chunk encoding and validation. The default build uses the checked implementation.
