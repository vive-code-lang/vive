# VVC reference-picture resampling

[geometry.vive](geometry.vive) computes the reference window, Q14 scale and
subpixel position for motion compensation. PPS offsets are measured in chroma
samples. The decoder stores them in luma samples, applies each axis's
subsampling factor, subtracts the current window before scaling, and adds the
reference window afterwards. The calculation keeps signed positions and size
products wide enough for long windows and high-resolution pictures.
[Native implementation](native-resampling.patch) · [Upstream coordinate correction](https://github.com/FFmpeg/FFmpeg/commit/cc583787bbecd4914fee7c2bf7f09463113822fe)

The registered decoder links the Surface workers from the FFmpeg reference-list
and inter-prediction objects. To compare original FFmpeg 8.1.1, corrected
native FFmpeg and Surface against two independent decoders, run

```sh
python3 ports/ffmpeg/h26x/vvc_resampling/check.py \
  "$STOCK_BUILD" "$CORRECTED_NATIVE_BUILD" "$SURFACE_BUILD" "$VIVE_LINK" "$FATE_SAMPLES" \
  --vvdec "$VVDECAPP" --vvenc "$VVENCAPP" --vtm "$VTM_SOURCE"
```

Enable VVC decoding, the VVC demuxer, rawvideo encoding, frame CRC and the
rawvideo muxer. The checker rebuilds small inter-coded streams in its temporary
directory. VVenC and VTM encode the pictures. The fixture changes their PPS
windows and retains the original compressed slice data. The production
decoder has no dependency on these programs.

| Stream | Pictures | Corrected native and Surface against VTM and scalar VVdeC | Original FFmpeg 8.1.1 |
| --- | ---: | ---: | --- |
| Official RPR_A_4 | 4 | 11,980,800 bytes match | 4 match |
| RPR_A_4 with shifted current/reference windows | 4 | 11,980,800 bytes match | 2 match |
| Unchanged 4608×64 seed | 2 | 1,769,472 bytes match | 2 match |
| Luma window crosses −32,768 | 2 | 1,769,472 bytes match | Decoder rejects the stream |
| PPS window crosses −32,768 | 2 | 1,769,472 bytes match | 1 matches |
| 4:2:2 and 4:4:4 with a shifted window | 2 each | 65,536 and 98,304 bytes match | 1 matches per stream |
| 8192×64 at horizontal scale 1.5 | 2 | 3,145,728 bytes match | 1 matches |

In the 4608×64 cases the changed window affects all three planes of the
inter-predicted picture. The intra picture stays byte-identical. The 8192-wide
case reaches positions where a signed 32-bit intermediate overflows. At
position 6,144, the product is 6,144 × 16 × 24,576 = 2,415,919,104.
[Direct geometry cases](geometry_check.py)

The independent references were VTM 24.0 and VVdeC 3.3.0-dev. Scalar VVdeC
and VTM agreed on all eight streams. On Apple arm64, VVdeC's NEON and
NEON_RDM paths differed from its scalar result at 1,114 bytes in the
8192-wide stream, with one thread as well as automatic threading on NEON_RDM.
The checker selects VVdeC's scalar path. [VTM revision](https://vcgit.hhi.fraunhofer.de/jvet/VVCSoftware_VTM/-/commit/ca331de230f27e0489df9d2fa6c006e2dcd2ed89) · [VVdeC revision](https://github.com/fraunhoferhhi/vvdec/commit/61ca759e0d6af48f58582fdeedcdd4f260558f4b) · [VVenC fixture encoder](https://github.com/fraunhoferhhi/vvenc/commit/7804c92e133983e5d81c88d0ae642201d73ee457)
