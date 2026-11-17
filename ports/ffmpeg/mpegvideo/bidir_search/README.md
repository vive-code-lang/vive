# Bidirectional motion-vector refinement

The MPEG B-picture encoder searches paired forward and backward motion vectors. The checked routine evaluates the starting pair, then visits up to 80 ordered perturbations, recording evaluated positions in FFmpeg’s 256-entry map. An improvement changes the center immediately. The worker combines both coding penalties with the distortion of the interpolated and averaged luma prediction. [Search](refine.vive) · [Native pixel callbacks](mpv_bidir_adapter.h)

Configure FFmpeg with `--enable-libvive-mpv-bidir`. On M5 and Xeon Platinum 8573C, all 640 direct searches matched stock in score, both vector pairs, and the final 16×16 scratch block. The cases exercise all five refinement levels at half- and quarter-pixel resolution. Combined with the checked full-pixel, fractional, distortion and vector-coding providers, 25 complete encoded outputs and 124 upstream vsynth FATE references matched on both machines. [Direct comparison](check.py) · [Input fixture](probe.c)

The implementation and direction table follow FFmpeg 8.1.1 `libavcodec/motion_est.c`, under LGPL-2.1-or-later.
