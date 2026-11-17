# VVC inter prediction pixels

The H.266 decoder blends inter and intra predictors, fetches the sample border used by optical flow, refines motion with PROF and BDOF, and searches motion offsets using bilinear prediction and SAD. These 15 callbacks operate on FFmpeg's existing pixel and intermediate buffers. PROF calculates its 4×4 predictions before writing the destination so an in-place call preserves all source samples.

Use FFmpeg 8.1.1 configured with VVC decoding. Enable `--enable-libvive-vvc-inter-pixels` on the candidate. The installed table selects the checked callbacks after platform initialization.

```sh
module="$PWD/ports/ffmpeg/h26x/vvc_inter_pixels"
for build in "$STOCK" "$VIVE"; do
    make -C "$build" -f Makefile -f "$module/probe.mk" vvc-inter-pixels-probe
done
python3 "$module/check.py" "$STOCK" "$VIVE" "$SAMPLES"
```

The probe compares 8-, 10- and 12-bit outputs, signed reference samples, both destination stride directions, interpolation phases, and border writes. It checks the effective callback table as well as scalar arithmetic. The decoder comparison covers five complete public H.266 conformance streams. Run `make -C "$build" SAMPLES="$SAMPLES" fate-vvc` in each build for the upstream references.

The checked algorithms derive from FFmpeg 8.1.1's `libavcodec/vvc/inter_template.c` and `dsp.c`, Copyright 2021–2023 Nuomi, licensed under LGPL-2.1-or-later.
