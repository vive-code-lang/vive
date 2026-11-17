# HEVC transform units

`--enable-libvive-hevc-unit` routes the decoder's transform-unit callback
through [Surface](unit.vive). It decodes coding-unit QP changes, selects scan
orders, and schedules luma and chroma prediction and residual decoding. The
same geometry calculation covers 4:2:0, both vertical 4:2:2 blocks and 4:4:4.
A subsampled 4×4 luma leaf reconstructs chroma at its parent's origin when
the fourth leaf arrives.

The [adapter](hevc_unit_adapter.h) exposes the active decoder and block
parameters, destination planes, entropy reader and registered prediction and
residual callbacks. The [cross-component workers](../hevc_cross/README.md)
supply both scale decoding and signed sample reconstruction, including when
only the transform-unit option is enabled.

Run `python3 ports/ffmpeg/h26x/hevc_unit/check.py --stock STOCK --checked
CHECKED` with configured FFmpeg 8.1.1 builds. This compares the order,
geometry and results of callbacks together with final decoder state and
diagnostics. The 1,600 cases include 305 rejected QP changes and 376 uncoded
chroma fills.
