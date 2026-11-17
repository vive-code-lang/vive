# VVC cross-component linear prediction

The decoder calls `intra_cclm_pred` to predict both chroma planes from reconstructed luma. Surface selects the available reference samples, downsamples luma according to the chroma format and sample location, fits one signed linear model per chroma plane, and writes the clipped predictions. The adapter borrows FFmpeg's frame planes and queries the coding tree for neighboring reconstructed samples.

Configure a candidate with `--enable-libvive-vvc-cclm` and a stock comparison build with the same VVC options. Build each probe and compare its output and public decoder frames:

```sh
module="$PWD/ports/ffmpeg/h26x/vvc_cclm"
for build in "$STOCK" "$VIVE"; do
    make -C "$build" -f Makefile -f "$module/probe.mk" vvc-cclm-probe
done
python3 "$module/check.py" "$STOCK" "$VIVE" "$SAMPLES"
```

The direct comparison covers left-only, top-only and combined prediction under 4:4:4, 4:2:2 and 4:2:0. It compares complete chroma buffers and row padding for forward and reversed strides. Run the configured `fate-vvc` target in each build for the upstream conformance references.

The checked implementation derives from FFmpeg 8.1.1's `libavcodec/vvc/intra_template.c`, Copyright 2021–2023 Nuomi, licensed under LGPL-2.1-or-later.
