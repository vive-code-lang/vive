# MPEG video inverse quantization

The [Surface workers](inverse.vive) build scan tables and reconstruct the
64 coefficients of a coded block. MPEG-1 oddifies the scaled AC terms.
MPEG-2 can use nonlinear quantizer steps and a final mismatch-control bit.
H.263 applies a signed bias and can predict every AC coefficient in a block.
The [adapter](mpv_quant_adapter.h) borrows FFmpeg's matrices and projects the
callback arguments into byte spans. The original initializer still installs
architecture-specific callbacks when available.

Configure the registered build with `--enable-libvive-mpv-quant`. Given a
stock and a checked FFmpeg build, run:

```sh
python3 ports/ffmpeg/mpeg12/quant/check.py "$stock" "$checked"
```

On M5 Max, both scan arrays and all 39,680 coefficient blocks produced by the
installed callback tables matched stock. Both builds also decoded the HHI
4:2:2 burst and Sony CT3 MPEG-2 FATE streams to the same 4 and 7 frame checksums
with CPU autodetection and with optional SIMD disabled.
