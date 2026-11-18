# MPEG-1/2 video encoder

The [macroblock writer](macroblock.vive) selects skip runs, field or frame
motion, quantizer changes and coded blocks. The [coefficient writer](coeff.vive)
encodes DC differences and run/level escapes and prepares motion-search costs.
Both write directly to FFmpeg's bit accumulator. [Headers](headers.vive)
cover sequences, GOPs, pictures, slices, quantization matrices, stereo and
closed captions. [Encoder options](options.vive) select profiles, levels,
frame-rate extensions and slice partitions. The adapter connects these
workers to FFmpeg's frame ownership, generic MPEG video encoder and AVOptions.

Configure with `--enable-libvive-mpeg12-encoder`. From the repository root:

```sh
python3 ports/ffmpeg/mpeg12/check.py "$stock" "$checked"
python3 ports/ffmpeg/mpeg12/driver.py ports/ffmpeg/mpeg12/encoder/check.c "$stock" "$checked"
```

The external archive and co-compiled forms both passed on M5 Max and Intel
Xeon Platinum 8573C. On Xeon, Clang built the M5 Surface frontend's C exports
with FFmpeg assembly enabled. Each build passed all nine `fate-vsynth1-mpeg1*`
and `fate-vsynth1-mpeg2*` cases, three upstream MPEG-2 decoder references
and `fate-mpeg12framerate`. The independent native driver matched 88 rate
selections and 64 encoder configurations. It compared all 144 packets from
the 36 accepted configurations, including custom matrices, P/B frames,
pan-scan, stereo and caption data, and the state and errors from 28 rejected
configurations.
