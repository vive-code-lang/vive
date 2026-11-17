# Four-vector and field motion search

The Surface worker searches the four 8×8 luma blocks of an H.263/MPEG-4 macroblock in order. It clips neighbor predictors at partial picture edges, updates the motion table after each block and includes the chroma and coding costs used to compare against 16×16 prediction. Interlaced search compares both field references for each half, records the selected field, and restores the frame search geometry. [Partition searches](parts.vive) · [Spatial prediction](predictors.vive) · [FFmpeg bindings](mpv_me_parts_adapter.h)

Configure FFmpeg with `--enable-libvive-mpv-me-parts`. On Apple M5 and Intel Xeon Platinum 8573C, 1,800 field searches and 523 four-vector searches matched stock in four real native encodes. The observations included costs, output vectors, field selections, predictor values and bounds. The combined six motion providers also matched 25 encoded outputs and all 124 selected upstream vsynth FATE references on both hosts. [Trace comparison](check.py) · [Capture fields](trace.h)

The implementation follows FFmpeg 8.1.1 `libavcodec/motion_est.c`, under LGPL-2.1-or-later.
