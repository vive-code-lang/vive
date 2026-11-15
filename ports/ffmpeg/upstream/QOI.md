# Vive QOI in FFmpeg

The optional `--enable-libvive-qoi` build replaces the registered QOI decoder and encoder in [FFmpeg 8.1.1](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1). [The checked Vive source](../qoi.vive) parses complete [QOI v1](https://qoiformat.org/qoi-specification.pdf) frames, implements all six chunk types, and handles RGB24, RGBA, color-space metadata, and either sign of the row stride. Its header admission uses FFmpeg’s default padded image-size limit. The decoder rejects extra chunks, truncated literals, runs that exceed the image, and invalid end markers. FFmpeg’s parser, image2/image2pipe formats, and the rest of FFmpeg stay in C.

The [adapter](qoi.patch) calls `vive_qoi_header` for dimensions, `vive_qoi_info` for channel count and color space, and `vive_qoi_decode_frame` or `vive_qoi_encode_frame` for the pixels. FFmpeg allocates its own frame or packet and propagates allocator errors. It presents row zero and the signed linesize as a bounded low-address byte view, a stride magnitude, and a direction flag. Vive reads and writes only the logical row bytes. A failed or short conversion publishes no frame or packet. The packed standalone API shares these pixel loops and emits tightly packed RGBA.

## Reproduce

From the repository root, build Core with its pinned Lean toolchain. The following commands build distinct stock and substituted binaries. Python 3.12+, Git, a C compiler, and GNU Make are required.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/upstream/qoi_build.py
python3 ports/ffmpeg/upstream/qoi_upstream_check.py
python3 ports/ffmpeg/qoi_check.py \
  --reference .research-cache/ffmpeg/vive-qoi-substitution/stock/ffmpeg \
  --fate-images .research-cache/ffmpeg/vive-qoi-substitution/stock/tests/data/images/qoi
```

The two checkers take `--report PATH` to write portable JSON; generated images and binaries stay in the ignored research cache. For the companion G.711 stock/substituted builds and FATE checks, use the [G.711 instructions](README.md). To exercise both substituted codecs in one executable, use the [combined build and checks](COMBINED.md).

## What passed

- Both stock and substituted FFmpeg passed the unchanged upstream `fate-lavf-qoi` and `fate-lavf-qoipipe` targets. Cross-decoding all 13 FATE images matched every one of the 5,271,552 RGBA bytes. The 13 compressed packets also matched exactly for this corpus. [Upstream callbacks and per-frame results](../results/qoi/upstream.json) · [Standalone packet cross-check](../results/qoi/standalone-fate.json)
- The stock QOI object files had no Vive references. The substituted decoder referenced the header, metadata, and decode exports; its encoder referenced the encode export. A small client called the real registered libavcodec callbacks with RGB24 and RGBA, both signs of input stride, and both signs of decoder output stride: eight combinations per build. Output format, linear color metadata, and logical pixels matched.
- In a separate FFmpeg link, seven refusal or incorrect-length replacements identified the actual callback and made FFmpeg exit without producing output. A second link retained the real emitted Vive code and denied only its 64-word color-cache allocation. Both encoder and decoder failed without producing output.
- The standalone differential also covers each opcode, 62-pixel run boundaries, RGB-to-RGBA expansion, short output, malformed headers, incorrect markers, truncated chunks, and guarded padded or reverse-order destinations.

The optional integration is configured with `--enable-version3` following FFmpeg’s external-library licensing rules. The [upstream notices](licenses/) and the [Vive project license](../../../LICENSE) apply to their respective sources.

Use `qoi_build.py --mode` to select the build configuration and `--out` to isolate it from retained results. The upstream checker exercises registration; the standalone QOI checker exercises the codec independently.
