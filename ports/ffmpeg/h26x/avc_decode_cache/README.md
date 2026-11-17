# H.264 macroblock prediction caches

H.264's CABAC and CAVLC decoders call the same two FFmpeg functions to locate
neighbouring macroblocks and prepare a slice's prediction caches. The
`avc-decode-cache` provider replaces both functions in both decoders.

[neighbours.vive](neighbours.vive) resolves raster and MBAFF frame/field
neighbours, tests slice membership and selects the left block layout. The
compiler's checked table image supplies FFmpeg's permanent layout pointer.
[edges.vive](edges.vive) computes available luma samples and fills the intra,
coefficient count and coded-block-pattern edges. [motion.vive](motion.vive)
transfers the two reference lists, motion vectors, motion differences and
direct flags, including frame-to-field and field-to-frame conversions.

The workers borrow FFmpeg's existing picture arrays and write the existing
slice caches. The same checked decisions run for one slice or many slices,
CABAC or CAVLC and either byte order.

From the repo root, build with the pinned archive. Use a stock build of the
same revision for the differential.

```sh
python3 ports/ffmpeg/h26x/avc_decode_cache/build.py vive --archive "$FFMPEG_ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/avc_decode_cache/check.py "$STOCK" "$OUT/link" \
    "$FATE_SAMPLES/h264-conformance/CAMP_MOT_MBAFF_L30.26l" \
    "$FATE_SAMPLES/h264-conformance/cvmp_mot_mbaff0_full_B.26l"
make -C "$OUT/vive" fate-h264 SAMPLES="$FATE_SAMPLES"
```

The differential runs the original and Surface workers at each observed
macroblock, compares the complete slice state after each call, and compares
the decoded frame output. Source algorithms are adapted from FFmpeg's
[libavcodec/h264_mvpred.h](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/h264_mvpred.h)
under LGPL-2.1-or-later.
