# libvpx encoder setup

The setup provider maps FFmpeg's VP8 and VP9 options to the installed libvpx encoder. Surface selects pixel layouts, profiles, quantizers, rate-control and buffer settings, and the controls for the main and optional alpha encoder. It sequences initialization, statistics loading and teardown. The adapter applies the plan to libvpx's public structs and control APIs. The [frame provider](../encode_frames/README.md) manages the packet queue and metadata. libvpx performs compression.

Configure both products with `--enable-libvpx` and select `--enable-libvive-libvpx-setup` for the Vive product. The combined builder detects the `vpx` pkg-config module. From the repository root run

```sh
python3 ports/ffmpeg/libvpx/check.py --stock "$OUT/stock" --vive "$OUT/vive" --samples "$SAMPLES"
python3 ports/ffmpeg/libvpx/encode_frames/check.py --stock "$OUT/stock" --vive "$OUT/vive"
```

The first command encodes odd-sized images in multiple layouts and compares decoded planes from the original FATE corpus, including frames with changing dimensions. The second compares ROI histories, delayed packets, alpha, HDR metadata, opaque references and two-pass statistics.
