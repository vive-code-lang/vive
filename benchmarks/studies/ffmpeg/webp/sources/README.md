# WebP decoder source snapshots

Preparation starts with public Vive commit `f57f315639bdfcb476a3c0efde4c636620bd07b6`. It takes the Core runtime headers and the checked decoder modules, `decode.c` and `webp.h` from that tree. The shared VP8 snapshot supplies the RIFF reader, the FFmpeg registration header and patch, and the predictor observer. These files come from `64e5a98896fdab3aab95f3f80d5d27d2247bc098`. [Public base](https://github.com/vive-code-lang/vive/tree/f57f315639bdfcb476a3c0efde4c636620bd07b6) · [Shared VP8 source](../../sources/vp8.patch)

| Decoder arm | Original Vive revision | Changes applied in order |
| --- | --- | --- |
| Initial transforms | `ea763d64f4ece412df9456e844f238f2f5e7a54e` | [Initial registered decoder](initial.patch) |
| Prefix lookup | `71cd8db60d159a6ccb349ec9197b8ec8b0155dbc` | Initial, then [prefix lookup](prefix.patch) |
| Predictor control | `b93c4e5c6492dd508eaf44021931224063520709` | Initial and prefix. The decoder inputs match the prefix revision byte for byte. |
| Predictor selected | `9cf49c03af5462567828ba0aec2e15df89146c95` | Initial, prefix, then [predictor rows and packed pixels](predictor.patch) |

The two intermediate predictor arms combine the control and selected versions of `ports/ffmpeg/webp/predict.vive` at the boundaries used by the original experiment. The predictor oracle retains the two `modes` entries from `64e5a9889:ports/ffmpeg/vp8/results/webp-lossless-predictor-profile-linux.json`. [Mode counts](predictor-modes.json)

Original Vive Core and decoder sources retain the repository's Apache-2.0 WITH LLVM-exception terms. The registered FFmpeg substitution and predictor observer retain their LGPL-2.1-or-later notices. The patches preserve the original source notices and FFmpeg context. [License](../../../../../LICENSE) · [Notices](../../../../../NOTICE)
