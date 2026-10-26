# FFmpeg in Vive

Implementation correction: historical `map` results here used a compiler-generated C loop that bypassed the checked map body. Core `fc13a806` removes that path and compiles the ordinary checked source. The recorded measurements and source-token counts retain their named revisions; they do not establish current-source performance or completion of the native-Vive migration. [Current native boundary](../../core/runtime/README.md)

This port uses FFmpeg 8.1.1 as an executable compatibility target for Vive. Checked `.vive` procedures implement the codec and container profiles below. The standalone command uses C for options, file and pipe I/O, and the native buffer boundary. Optional upstream builds run checked code in registered FFmpeg callbacks, with the original FFmpeg build as the control. The stock source revision is `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Upstream source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1) · [Component inventory](results/inventory.json)

| Implemented path | Supported inputs and outputs | Compatibility checks |
|---|---|---|
| G.711 A-law and μ-law | Packed S16LE PCM to either law and back, mono or stereo | Both full sample domains, files/pipes, actual FFmpeg codec callbacks and upstream FATE |
| RIFF/WAVE | Little-endian RIFF, one `fmt ` and one `data` chunk, PCM16/A-law/μ-law, classic or extensible headers, 4-bit IMA WAV input | Padded unknown chunks, chunk order, truncated files, channel/rate/frame validation, FFmpeg readback and bit-exact headers |
| Streaming WAVE | PCM16 from FFmpeg’s nonseekable WAVE muxer to PCM, either G.711 law or FLAC. The RIFF and data chunks may have unknown lengths. | All four outputs produced 4,096 stereo samples before input EOF. Finite streams preserve the next reader’s bytes. [Streaming commands and failures](wav_stream.md) |
| QOI v1 | Standalone RGBA images and upstream RGB24/RGBA frames with padding or negative row stride | All six opcode families, all 13 FATE frames, file and pipe FATE, live callback and allocation-refusal checks |
| IMA ADPCM WAV | Four-bit mono/stereo decoding into interleaved PCM or native FFmpeg S16P planes | 2,878 blocks against stock, all step indices and nibbles, partial final blocks, five FATE cases on each build |
| YUV4MPEG2 | Progressive 8-bit 4:2:0 streams, odd dimensions, rational rates and frame tags | 83 standalone frames, upstream packet timestamps and seek, two FATE targets, signed frame strides and both wrapped-frame and packet mux paths |
| Native FLAC | 16-bit mono/stereo decode, including LPC. The default PCM16 encoder emits constant, verbatim or fixed-prediction Rice subframes, with independent or left/side stereo. | Packet boundaries, CRCs and allocation refusals, 13 upstream FATE cases per build, independent libsndfile and FFmpeg decode, frame timestamps and STREAMINFO |
| Packed 24-bit PCM | Signed S24BE samples to and from FFmpeg’s left-justified S32 representation | All 16,777,216 wire values in both registered codecs, MOV FATE, unaligned buffers, and paired C and Core authoring trials |
| Fixed-point audio volume | Signed 16-bit packed or planar AVFrames in the upstream filter graph | Every S16 input at 17 gain settings, frame sharing, FATE, and shims that refuse before output publication |
| H.264 and HEVC packet extraction | Start-code scanning, emulation-prevention removal, skipped positions and bit length in real FFmpeg decoders | 12,160 parser inputs and 67 complete decoded frames across five streams |
| H.264 picture reconstruction | Full and DC-only 4×4 inverse transforms for 8-bit pictures on little-endian hosts | Both checked callbacks replayed against stock on 1,155 real calls from Baseline and High streams. High 10 retained upstream dispatch. |
| PNG and APNG rows | All five scanline filters, packed and 16-bit pixels, ordinary and in-place Adam7 passes. FFmpeg and zlib handle chunks, inflation and compositing. | 41 known-pixel files, 39 FATE frames and 1,024 traced checked calls. Invalid-filter handling and refused writes were exercised in the registered decoder. |
| Standalone PNG | Static RGB8/RGBA8 file or stdin to RGBA8, including split IDAT chunks, RGB transparency and Adam7. Vive validates chunks/CRCs, selects pass geometry and assembles pixels. System zlib inflates the selected bytes. | 38 independent images, 13 eligible upstream-generated FATE images, malformed-file and allocation refusal tests in the CLI and native adapter. [Profile and checks](png_file.md) |
| QuickTime Animation | RGB24 keyframes, deltas and duplicates in the registered FFmpeg decoder. Other depths and the encoder use upstream FFmpeg. | The official 34-frame RGB24 sample and the generated 50-frame FATE test matched stock. A damaged delta preserved the preceding frame so decoding could continue. [Ownership and timing](results/qtrle/) |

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

`-` selects stdin or stdout. Raw audio and YUV4MPEG2 process bounded blocks or frames. A Y4M pipe can emit frames while its producer remains open. The WAVE reader streams PCM to raw audio or FLAC, including from an unknown-length FFmpeg pipe. When audio precedes the format in a finite pipe, it temporarily saves that out-of-order chunk. Complete-image and compressed FLAC inputs map regular files or spool pipes. FLAC→WAVE measures the decoded payload so an unknown STREAMINFO sample count produces a correct RIFF header. The FLAC encoder accepts mono/stereo PCM16 and writes sample counts, frame-size bounds and a checked PCM MD5 into seekable output. A nonseekable output uses the format’s unknown totals and digest. Raw `-ar` and `-ac` describe input. Resampling, remixing, RF64 and RIFX remain outside this standalone profile. [FLAC files and pipes](flac_output.md) · [Streaming WAVE](wav_stream.md)

## Check the port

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

The source registry contains 607 decoders, 275 encoders, 366 demuxers, 184 muxers and 593 filters. Each checked profile above covers specific formats and execution paths. Full H.264 video, multiplexed containers, the general CLI, network protocols, devices and hardware acceleration still require independent porting and validation. [Porting sequence and acceptance workloads](PORTING.md)
