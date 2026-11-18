# FFmpeg 8.1.1 combined builds

See the [subsequent 988-package build](combined-988.md) for the latest qualification and runtime results.

At [e62b9fd94c](https://github.com/vive-code-lang/vive/commit/e62b9fd94c63e8eb4c32779f34d2d74e72ffe420), the combined build linked the retained Surface providers into upstream `ffmpeg`, `ffprobe` and `ffplay`. Each stock and checked build ran its configured software FATE targets using the same sample tree. All six make processes exited 0. Each pair had identical target lists and outcomes. The only extra registered component was `vp8_vive`, which explicitly selects the Surface raster decoder.

| Host and profile | Installed packages | Archives | Caller objects importing checked entries | Imports | FATE passes per build |
|---|---:|---:|---:|---:|---:|
| Apple M5 Max, builtin | 969 | 995 | 847 | 6,429 | 5,341 |
| Xeon Platinum 8573C, builtin | 968 | 994 | 864 | 6,513 | 5,343 |
| Same Xeon, GPL and hardware SDKs | 968 | 994 | 873 | 6,577 | 5,392 |

Packages are installation recipes. Configure selects the callers available on the host, and several caller objects can import the same checked entry. Each build also includes five co-compiled units. The [object inventory](../../inventory_objects.py) found changed source or provider dependencies in 980 of 2,086 original C units on M5, 1,002 of 2,179 on Xeon, and 1,024 of 2,247 in the GPL/SDK build. These counts describe source inputs. A file can include a changed header while all its functions still execute upstream code. The remaining upstream units include codec implementations, containers, filters, dispatch and operating system interfaces.

## Focused comparisons

- Both hosts decoded all 61 WebM VP8 conformance streams with stock and `vp8_vive`. The 1,574 packets produced 1,572 visible pictures and 130,562,533 matching decoded bytes per decoder. [Decoder probe](../../vp8/decoder/check.py)
- Both hosts matched 11,264 destination buffers across all 44 half-pixel DSP callbacks. The registered predictor now handles pictures whose source and destination occupy the same plane. Two scaler operations with different signatures had also shared a linker symbol. Each now has its own entry. [Prediction probe](../../hpel/check.py)
- The MXF header reader matched stock on ten complete files, ten seek sequences and fifteen damaged or run-in variants on each host. [MXF probe](../../mxf/check.py)
- The Linux SDK build matched all 128 AV1 VDPAU descriptors and 96 NVDEC pictures plus seven tile submissions. Rockchip MPP matched 100,800 bytes over 72 decoder sessions and 93,586 bytes over 72 encoder sessions. The probes used real SDK types and simulated the device calls. Hardware execution and its speed remain unmeasured. [AV1 probe](../../av1/hardware_check.py) · [Rockchip probes](../../rkmpp/README.md)

The standalone StereoTools differential exposed a NaN payload difference on Xeon that also reproduces with the earlier worker. The functional runs above do not measure native throughput.

## Reproduce and inspect

Use the [combined builder](../../upstream/media.md) with `--mode both --profile builtin --ffplay`, the pinned upstream archive and the Vive revision above. The M5 run used Apple Clang 21.0.0, macOS deployment target 14.0 and an explicit SDL2 prefix. Xeon used Ubuntu Clang 18.1.3, NASM, SDL2 and libbs2b. The third run added `--gpl` and made VDPAU 1.5, NVCodec headers 13.0.19.0 and Rockchip MPP 1.3.10 discoverable. The software selector excluded one hardware target on each host. Run the comparison after both builds complete.

```sh
python3 ports/ffmpeg/upstream/fate/run.py --suite software --samples "$SAMPLES" \
  --stock "$OUT/stock" --vive "$OUT/vive" --out "$OUT/fate" -j "$JOBS"
python3 scripts/artifacts.py restore ffmpeg-811-combined-969 --from release
```

The [archive](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/ffmpeg-811-combined-969-20261118.tar.gz) restores under `combined-969/{m5,xeon,xeon-gpl-sdk}`. Each directory contains the build receipt, provider manifest, original object inventory, per-target FATE table, arm summaries and focused probe results. All 33 restored files matched the originals byte for byte. The [previous checkpoint](../2026-11-17/QUALIFICATION.md) records the earlier 481-package success and the failures during integration.
