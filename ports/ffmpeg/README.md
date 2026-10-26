# FFmpeg in Vive

This port uses FFmpeg 8.1.1 as a compatibility target for Vive. The codec kernels, WAVE parser and WAVE writer are checked `.vive` procedures. The standalone command uses C for option parsing, file and pipe I/O, and passing buffers to Vive. The integration under `upstream/` replaces selected codec callbacks in a real FFmpeg build so FFmpeg still controls packetization, timestamps and frame allocation. The stock reference is built from commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [Upstream source](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1)

| Implemented path | Supported inputs and outputs | Compatibility checks |
|---|---|---|
| G.711 A-law and μ-law | Packed S16LE PCM to either law and back, mono or stereo | Both full sample domains, files/pipes, actual FFmpeg codec callbacks and upstream FATE |
| RIFF/WAVE | Little-endian RIFF, one `fmt ` and one `data` chunk, PCM16/A-law/μ-law, classic or standard extensible headers | Padded unknown chunks, chunk order, truncated files, channel/rate/frame validation, FFmpeg readback and bit-exact header comparisons |
| QOI v1 | Standalone RGBA images and upstream RGB24/RGBA frames with padding or negative row stride | All six opcode families, all 13 FATE frames, file and pipe FATE, live callback and allocation-refusal checks |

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
```

`-` selects stdin or stdout. Raw audio streams in blocks. WAVE inputs need the declared RIFF length and the whole chunk directory. The host maps regular files and spools nonseekable inputs when WAVE or a complete image requires a known size. The `-ar` and `-ac` options describe raw input. The audio port preserves sample rate and channel layout. Resampling, channel remixing, multiple streams, RF64, RIFX and unknown-size WAVE are outside this profile. The QOI command processes one frame; the upstream integration exercises FFmpeg's packet/frame lifecycle.

## Check the port

```sh
python3 ports/ffmpeg/check.py --fate
python3 ports/ffmpeg/qoi_check.py
python3 ports/ffmpeg/upstream/build.py
python3 ports/ffmpeg/upstream/build.py --vive-lib .research-cache/ffmpeg/vive/libvive_g711.a
python3 ports/ffmpeg/upstream/check.py --fate
python3 ports/ffmpeg/upstream/qoi_build.py --mode stock
python3 ports/ffmpeg/upstream/qoi_build.py --mode vive
python3 ports/ffmpeg/upstream/qoi_upstream_check.py
```

The audio suite enumerates every signed 16-bit input to each G.711 encoder and every possible codeword to each decoder. The WAV tests compare exact audio, format and framing, and check the complete header where upstream's bit-exact command emits one. Reference outcomes on malformed inputs are recorded separately because FFmpeg sometimes recovers from files the Vive parser explicitly refuses. QOI encoding is tested by comparing decoded pixels in both directions. The 13 FATE images also produced identical compressed packets. [G.711 substitution](upstream/README.md) · [QOI substitution](upstream/QOI.md)

## Language work

`bytes` and `mutbytes` let ordinary Vive procedures read packed host input and write caller-owned output without allocation. `bytes.store` checks both offset and byte value. The wrapper rejects overlapping writable ranges and preserves its scalar result on failure. General little-endian helpers live in `core/std/byte_io.vive`, shared by the PCM and RIFF code. These are executable reference and native checks; the whole port has no end-to-end formal correspondence theorem. [Borrowed byte views](../../core/bench/byte-views/README.md)

Whole-command timing measures startup, file I/O, demux, codec and mux. The in-process comparison measures the same FFmpeg `AVCodec` APIs in stock and substituted builds. The standalone executable handles a smaller CLI profile, so its elapsed time cannot be used as the codec speed ratio. `source_cost.py` counts actual source tokens with two named encodings. Source size and the cost to an agent of writing or repairing a change are separate quantities. [Process measurements](results/)

## Porting order

1. Exercise packed data and ownership with G.711, RIFF/WAVE and QOI. Keep the stock oracle and a build that actually invokes the Vive implementations.
2. Use the codec profiles to improve general table/bitstream operations, buffer addressing and diagnostics; rerun the same corpus and packet sizes after each change.
3. Add a stateful audio decoder and a multi-frame container before expanding to filters and resampling. Check actual timestamps, seeking, flush/drain, malformed streams and channel layouts against FFmpeg.
4. Expand to mainstream compressed video, audio and multiplexed streams. Use upstream's codec and format inventory and applicable FATE tests to identify uncovered components. CLI option behavior, filters, devices and hardware acceleration each need their own acceptance cases.
