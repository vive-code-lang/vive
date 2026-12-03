# Find a codec and check its output

Choose the path your application calls. The standalone tools accept the inputs listed in their command guides. Inside FFmpeg, a provider supplies checked procedures to a particular codec, parser or DSP callback. The provider selection determines which operations a configured binary runs in Vive. To find a registration by its exact FFmpeg name, search the dated inventory. [Registration inventory](results/inventory.md) · [Commands](README.md#find-a-command-or-component) · [Libraries and containers](libraries.md)

## Audio

| Task | Guide |
| --- | --- |
| Convert packed or planar PCM, including 24-bit samples | [Linear PCM](pcm/README.md) · [Special layouts](pcm/special/README.md) · [DVD and Blu-ray](pcm/disc/README.md) |
| Compare companded or differential samples | [G.711](upstream/README.md#g711) · [ADPCM](adpcm/README.md) · [IMA WAV](upstream/ima.md) |
| Decode lossless audio or write a FLAC stream | [FLAC packets](flac_decode.md) · [FLAC on a pipe](flac_stream.md) · [FLAC output](flac_output.md) · [Monkey’s Audio](ape/README.md) · [MPEG-4 ALS](als/README.md) · [WavPack](wavpack/README.md) |
| Compare framing, decoded PCM and encoder output | [AAC and LATM](aac/README.md) · [MPEG Layers I–III](mpaudio/README.md) · [Built-in Vorbis I](vorbis/README.md) |
| Read an identification header or find a packet boundary | [Opus framing and duration](opus/README.md) · [AMR parser](amr_parser/README.md) |

## Pictures and video

| Task | Guide |
| --- | --- |
| Decode or encode a still image | [PNG input](png_file.md) · [PNG output](png_encode.md) · [JPEG](mjpeg/README.md) · [JPEG 2000](jpeg2000/README.md) · [Lossless WebP](webp/README.md) · [Lossy WebP](vp8/README.md) · [QOI](upstream/QOI.md) · [Netpbm](pnm/README.md) |
| Follow frame disposal, deltas or duplicate pictures | [APNG](apng/README.md) · [GIF](gif_images/README.md) · [QuickTime Animation](upstream/qtrle.md) |
| Trace a software decode from packet to displayed picture | [H.264 / AVC](h26x/AVC_COVERAGE.md) · [H.265 / HEVC](h26x/HEVC_COVERAGE.md) · [H.266 / VVC](h26x/VVC_COVERAGE.md) |
| Check reference frames and resolution changes | [VP3, VP4 and Theora](vp3/README.md) · [VP8](vp8/decoder/README.md) · [VP9](vp9/README.md) |
| Inspect a packet before hardware reconstructs the picture | [AV1 parser, decoder and device submission](av1/README.md) · [VP9 device paths](vp9/device/README.md) |
| Reproduce an intermediate or lossless video profile | [ProRes and ProRes RAW](prores/README.md) · [FFV1 rows and slices](ffv1/rows/README.md) · [Snow decoder](snow_decoder/README.md) · [Snow encoder](snow_encoder/README.md) |

## Run a focused comparison

From the Vive repository root, prepare the compiler and the source archive. For a comparison across codecs, build the stock and checked products. For an isolated provider, use the builder in its guide. Set `SAMPLES` to the absolute path of your FFmpeg FATE sample tree for tests that consume real media. The Vorbis guide walks through editing a worker, rebuilding its callers and replaying the first differing sample. [Source and compiler setup](upstream/README.md#prepare-the-source-and-compiler) · [Combined build](upstream/media.md#build-and-compare) · [Vorbis workflow](vorbis/README.md#build-and-iterate)

Given a paired build rooted at `$OUT`, the AAC runner takes **build directories** because it compiles clients against their libraries. The VP9 media runner takes **executables** because it decodes through the command line. These commands use the same paired build with the respective providers enabled.

```sh
python3 ports/ffmpeg/aac/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --samples "$SAMPLES" --case latm-transport
python3 ports/ffmpeg/vp9/check.py --stock "$OUT/stock/ffmpeg" --vive "$OUT/vive/ffmpeg" \
  --samples "$SAMPLES"
```

## Interpret the comparison

| Question | What to inspect |
| --- | --- |
| Did the build include the provider? | Record the configured provider names and inspect the report for the FFmpeg objects that call the checked procedures. [Provider delivery](upstream/media.md#provider-delivery) |
| Did the sample reach those calls? | Use a trace, a deliberate refusal or an instrumented decode. The AVC source audit identifies native functions that ran for each chosen input. [Source audit](h26x/AVC_COVERAGE.md#reproduce-a-source-audit) |
| Which observable behavior agrees? | Name the comparison unit, such as packet bytes and timestamps, decoded samples, visible pixel planes or error returns. A parser check observes framing. A hardware pixel check also needs a successful decode on the named device. [AV1 checks](av1/README.md#compare-with-stock) |
| Which revision and machine produced the result? | Follow the codec’s receipt for its provider set, reference build, samples, target CPU and exclusions. The combined qualification records a specific cross-codec run. [Combined qualification](checkpoints/2026-11-18/combined-988.md) |

When adding a provider, update its family guide with the public entry point, the FFmpeg services it calls and a command that exercises it. Link the dated evidence there so a reader can recover the exact build and input. [Port acceptance](PORTING.md#full-port-acceptance) · [Documentation standard](../../docs/documentation.md)
