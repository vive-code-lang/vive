# H.264 macroblock deblocking

Both libavcodec macroblock entry points use one scheduler. [macroblock.vive](macroblock.vive) derives the slice thresholds, filters a mixed frame/field left boundary when present, then visits vertical and horizontal edges in decoding order. In MBAFF mode it selects the neighbor and residual for each of the eight luma segments and derives separate quantizers for each half of each plane.

[thresholds.vive](thresholds.vive) maps H.264 QP indices to alpha, beta and four clipping limits. It selects weak or strong filtering at the registered DSP callback, including the chroma bias and the non-contiguous boundary strengths used by MBAFF. The existing directional cache and DSP interfaces supply the neighboring blocks and apply the pixel changes.

The combined FFmpeg build enables `--enable-libvive-avc-deblock`. A focused build and an exhaustive threshold comparison can also run from the repository root:

```sh
export PYTHONPATH=ports/ffmpeg
H26X="$PWD/ports/ffmpeg/h26x"
O=/tmp/vive-avc-deblock
python3 -m h26x.avc_deblock.build stock --out "$O" --archive "$FFMPEG_ARCHIVE" --core "$PWD/core"
python3 -m h26x.avc_deblock.build vive --out "$O" --archive "$FFMPEG_ARCHIVE" --core "$PWD/core"
make -C "$O/stock" -f Makefile -f "$H26X/service_check.mk" \
  CHECK_SOURCE="$H26X/avc_deblock/check.c" CHECK_LIB="$O/link/libvive_avc_deblock.a" \
  CHECK_OUT="$O/check-thresholds" "$O/check-thresholds"
"$O/check-thresholds"
```

The table differential compares 160,368 weak, strong and suppressed decisions with the pinned FFmpeg tables, including all clipping-strength patterns, skips and both MBAFF strength strides. [Registered entry points](ffmpeg.patch)
