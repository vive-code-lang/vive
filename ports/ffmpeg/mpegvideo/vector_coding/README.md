# MPEG motion-vector coding range

The checked worker selects an f-code from the picture’s motion vectors and macroblock variances. It applies the MPEG-2 and Microsoft MPEG-4 search limits and preserves the tie order across candidate f-codes. Before encoding, separate workers repair vectors that exceed the chosen range. They support four-vector macroblocks, field selection, vector clipping and conversion to intra coding. [Vector selection and repair](vectors.vive) · [FFmpeg bindings](mpv_me_vectors_adapter.h)

With `--enable-libvive-mpv-me-vectors`, Apple M5 and Intel Xeon Platinum 8573C matched the stock f-code, vector table and both macroblock type tables across 512 direct cases. With the checked full-pixel, fractional and distortion providers, 25 complete encoded outputs and 124 upstream vsynth FATE references matched stock on both hosts. [Direct comparison fixture](probe.c) · [Encoded outputs](../motion_search/check.py)

The implementation follows FFmpeg 8.1.1 `libavcodec/motion_est.c`, under LGPL-2.1-or-later.
