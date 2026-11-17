# HEVC cross-component prediction

In a range-extension stream, the decoder can predict a chroma residual
from the reconstructed luma residual. Surface decides when the syntax is
present, reads the unary magnitude and optional sign from the component's
CABAC contexts, and applies the signed factor to a block. A coded chroma
block adds that prediction to its own coefficients. An uncoded chroma block
uses the prediction directly. The same worker handles both chroma planes
and both host byte orders. [Surface](prediction.vive) · [FFmpeg callbacks](ffmpeg.patch)

`--enable-libvive-hevc-cross` registers these workers in the decoder.
Run `python3 ports/ffmpeg/h26x/hevc_cross/check.py --stock STOCK --checked
CHECKED --samples SAMPLES` with matching FFmpeg 8.1.1 builds. The direct
probe compares the original and Surface paths on initialized FFmpeg CABAC
states, including the bit position, arithmetic registers and context
probability updates. It checks replacement and addition at signed 16-bit
boundaries. Five upstream FATE cases compare the registered builds with
the release's decoded-frame references.

On Apple arm64, a counted relink of the QMATRIX 4:4:4 stream observed
36,909 replacement blocks and 11,431 additive blocks, including 3,598 and
4,391 with a nonzero prediction factor. The PERSIST_RPARAM stream exercised
457 replacement and 8,483 additive blocks.
