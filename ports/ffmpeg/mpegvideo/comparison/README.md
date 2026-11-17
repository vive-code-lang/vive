# Motion-compensated distortion

The checked comparison constructs full-, half- and quarter-pixel predictions. It projects chroma coordinates, selects the interpolation phase, places rectangular quarter-pixel tiles, and compares the predicted luma and chroma against source pixels. Direct mode derives forward and backward vectors from the colocated block and picture times, then interpolates and averages the two references. FFmpeg supplies the reference views, scratch buffer and CPU-selected pixel routines. [Prediction](prediction.vive) · [Pixel bindings](mpv_me_compare_adapter.h)

Enable the provider with `--enable-libvive-mpv-me-compare`. On M5 and Xeon Platinum 8573C, 3,528 direct comparisons of half/quarter phase, partition, negative coordinates, chroma and out-of-range direct vectors matched stock. Combined with the checked full- and fractional-pixel searches, it matched 25 complete encoded outputs and 124 upstream vsynth FATE references on each host. [Distortion oracle](probe.c) · [Encoded stream comparison](../motion_search/check.py)

The implementation follows FFmpeg 8.1.1 `libavcodec/motion_est.c`, under LGPL-2.1-or-later.
