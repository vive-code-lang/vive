# MPEG-1/2 coefficient and motion coding

The [Surface encoder](coeff.vive) selects run/level codes, writes escapes,
predicts DC differences and emits motion-vector residuals. It builds the AC
length, motion penalty and minimum-fcode tables used by motion search. The
[bit writer](../../bitstream/msb_write.vive) updates FFmpeg's accumulator
and borrowed output buffer directly.

Configure with `--enable-libvive-mpeg12-encoder`. Use [the registered codec
check](../check.py) to compare packets, decoded frames and parser metadata.

All nine upstream `fate-vsynth1-mpeg1*` and `fate-vsynth1-mpeg2*` encoder
tests passed on M5 Max. They cover MPEG-1 B frames, MPEG-2 4:2:2, interlaced
motion, integer IDCT, alternate intra VLC and threaded encoding. Four
independent moving-pattern streams produced identical compressed bytes and
fourteen matching decoded frames apiece.
