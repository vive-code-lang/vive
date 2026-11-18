# Half-pixel motion prediction

[The Surface kernel](predict.vive) implements FFmpeg’s 44 registered HpelDSP put and average callbacks. It handles 2-, 4-, 8- and 16-pixel rows, horizontal, vertical and diagonal half-pixel offsets, and both interpolation rounding modes. Each callback passes signed row strides directly. The function table preserves upstream’s two-pixel diagonal averaging behavior, which stores the prediction without blending the prior destination.

[check.c](check.c) compares whole destination buffers and padding against FFmpeg’s portable C and native CPU dispatch. The registered `hpel` feature is exercised by the VP3, Theora, VP5 and VP6 original-media FATE tests.

Run the direct comparison with `python3 ports/ffmpeg/hpel/check.py "$STOCK" "$CHECKED_HEADERS"`.
