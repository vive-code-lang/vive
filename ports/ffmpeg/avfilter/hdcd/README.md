# HDCD audio decoding

FFmpeg's `hdcd` filter reads control bits from the least significant bits of
valid PCM samples. It decodes Type A and Type B packets, changes peak extension
and gain at sample boundaries, and expires the control code when its timer runs
out. Stereo mode shares a gain request when both channels agree. Independent
mode keeps a separate envelope for each channel.

- [detector.vive](detector.vive) owns the 64-bit shift register, packet checks,
  sparse lookahead, sustain timers and detection statistics.
- [process.vive](process.vive) schedules scanning and rendering. The detector
  reads the boundary sample before its new control settings take effect.
- [samples.vive](samples.vive) widens packed or planar signed samples, applies
  the peak curve and fixed-point gain ramps, and generates the four analysis
  tones. [tables.vive](tables.vive) stores the pinned Q23 gain coefficients
  and all 9,856 peak values as 46 exact affine segments.
- [driver.vive](driver.vive) selects formats and rates, initializes the
  decoder, transfers frames and reports the accumulated state. The native
  adapter maps these calls onto FFmpeg's negotiated formats, AVFrame buffers,
  logging API and downstream link.

The filter accepts mono or stereo signed 16- and 32-bit PCM, including planar
input, and emits packed signed 32-bit PCM. The `bits_per_sample` option selects
the valid high bits of 32-bit input. A 16-bit input always uses its 16 bits.

From the repository root, build the registered binaries against the pinned
FFmpeg 8.1.1 archive. The FATE samples directory contains the upstream
`filter/`, `audiomatch/` and `wavpack/` fixtures.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.hdcd.build stock --out /tmp/hdcd-build --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.hdcd.build vive --out /tmp/hdcd-build --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.hdcd.check /tmp/hdcd-build/stock/ffmpeg /tmp/hdcd-build/vive/ffmpeg --samples /path/to/fate-suite --native
```

The decoder and coefficient data are derived from `libavfilter/af_hdcd.c` in
FFmpeg revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Preserve its
[BSD redistribution notice](LICENSE.upstream) in source and binary distributions.
