# HEVC residual inverse quantization

`--enable-libvive-hevc-quant` routes CABAC residual reconstruction through
two Surface procedures. One computes the luma or chroma QP, inverse scale,
rounding shift and scaling-matrix slot for a transform block. The other
applies that plan to each group of decoded signed coefficients and writes
them to their raster positions. It handles 4×4 through 32×32 transforms, DC
overrides, scaling-list replication, saturation and transform bypass.
[Workers](quant.vive) · [Registration](ffmpeg.patch)

FFmpeg 8.1.1 uses a multiplier of 40 for effective 12-bit QP 74 and 75.
Both entries lie in the zero-initialized tail of the decoder's quotient and
remainder tables. The Surface plan preserves those values. The FATE media
files `hevc/12bit-444-qp74.hevc` and `hevc/12bit-444-qp75.hevc` exercise
both entries. Each decodes to one stock-identical frame. Both frames differed
when the regular six-step multiplier pattern was extended through QP 75.

FFmpeg's entropy decoder supplies coefficient positions, levels and signs.
The [parameter-set reader](../hevc_scaling/README.md) supplies the matrices.
The [transform workers](../hevc_dsp/README.md) consume the reconstructed
coefficients, including their separate transform-skip dequantization step.

Run `python3 ports/ffmpeg/h26x/hevc_quant/check.py --stock STOCK --checked
CHECKED --samples SAMPLES` with FFmpeg 8.1.1 builds that enable the software
HEVC decoder, HEVC demuxer, scale filter, rawvideo encoder and framecrc muxer.
The check compares fourteen upstream FATE references and exercises sparse
signed coefficients and unmodified destination cells in both byte orders.
