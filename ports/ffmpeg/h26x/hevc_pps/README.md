# HEVC picture parameter sets

FFmpeg’s registered HEVC decoder and parser call `ff_hevc_decode_nal_pps` to install a picture parameter set. With `--enable-libvive-hevc-pps`, [pps.vive](pps.vive) reads the PPS, resolves its sequence parameter set, validates tile and deblocking syntax, and handles the range, multilayer, 3D and screen-content extensions. These include colour-mapping octants, depth lookup tables and palette initializers. A duplicate packet keeps its existing object. A failed replacement releases the candidate and preserves the published object. [close.vive](close.vive) releases the SPS reference and the FFmpeg-owned allocations.

The reader uses Surface’s [shared H.26x Golomb operations](../golomb.vive) and padded bit cursor. The [adapter](pps_adapter.h) binds FFmpeg’s private fields, diagnostics and allocation services. It synchronizes the native bit cursor at shared helper calls and reports the final cursor to FFmpeg, including after a refused replacement. The scaling-list decoder and tile-map initializer are separate calls to the ordinary FFmpeg entry points, so their Surface providers can be enabled in the same build.

Run the differential from the repository root against a configured FFmpeg 8.1.1 build with the HEVC decoder, parser, raw demuxer, rawvideo encoder and framecrc muxer.

```sh
python3 ports/ffmpeg/h26x/hevc_pps/check.py --stock /path/to/stock-build \
  --out /tmp/hevc-pps --fate-samples /path/to/fate-suite
```

The runner relinks FFmpeg’s original decoder with the Surface-backed parameter-set object. It compares 55 calls on persistent parser state, including decoded fields, table dimensions and values, cursor position, diagnostics, object identity, duplicates, allocation refusals and malformed or truncated syntax. It checks seven upstream FATE references across PPS replacement, tiles, wavefronts, range extensions, scaling lists and transform skipping. Add `--full` to run seeded mutations of the PPS histories and every configured HEVC conformance reference. On Apple arm64, 3,672 additional mutated or truncated calls matched stock and all 162 configured conformance references passed with the Surface reader.
