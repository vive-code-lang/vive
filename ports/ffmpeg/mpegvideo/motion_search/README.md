# MPEG motion estimation

The MPEG-family and Snow encoders share FFmpeg’s enhanced predictive zonal search (EPZS). The checked worker seeds motion vectors from spatial and temporal predictors, measures each candidate once per cache generation, and adds the motion-vector coding penalty before choosing a winner. The encoder keeps the pixel blocks, interpolation functions, and distortion callbacks selected for the current CPU. [Search entry](epzs.vive) · [Candidate evaluation](candidate.vive) · [Native bindings](mpv_search_adapter.h)

The search supports all eight upstream patterns. The small and variable diamonds preserve direction and boundary order. Hexagon, multi-hexagon, large-to-small and exhaustive patterns clip against the current motion limits. Shape-adaptive search keeps an ordered list of minima, including the tie order of FFmpeg’s quicksort. [Diamonds](diamond.vive) · [Wide searches](wide.vive) · [Shape-adaptive search](adaptive.vive)

On Apple M5 and Intel Xeon Platinum 8573C, 1,216 EPZS cases matched the stock encoder’s score, vector, skip flag, generation, and both 64-entry maps. The corpus includes cache-generation rollover, tied candidates, clipped predictors, quarter-pixel vector units, and prepass metrics. On each machine, 25 complete encoded outputs matched stock and all 124 selected upstream vsynth FATE references passed. These measurements cover full-pixel search and limits. [Direct oracle](probe.c) · [Packet comparisons](check.py)

Run the following against configured FFmpeg builds with the upstream MPEG, H.261/H.263 and Snow encoders. Configure the replacement with `--enable-libvive-mpv-search`.

```sh
python3 ports/ffmpeg/mpegvideo/motion_search/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/mpegvideo/motion_search/check_states.py "$STOCK" "$CHECKED"
```

The Surface algorithm follows FFmpeg 8.1.1 `libavcodec/motion_est.c`, `libavcodec/motion_est_template.c` and `libavutil/qsort.h`, under LGPL-2.1-or-later.
