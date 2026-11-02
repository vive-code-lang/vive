# FFmpeg Sobel fixtures

`rows.vive` and `vive_sobel.h` come from Vive's original FFmpeg 8.1.1 Sobel port. The checked rows implement the behavior of FFmpeg's `libavfilter/convolution.h` and `libavfilter/x86/vf_convolution.asm`. Both files carry their original LGPL-2.1-or-later notices. The upstream reference is FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. [FFmpeg license](../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)

The input is the original benchmark's generated gray pattern, `(109*x + 149*y + 7*x*y) mod 256`. The fixture contains four copies of the 1920 × 1080 frame. `stock-gray.raw.gz` is the first complete output of the original stock FFmpeg gray Sobel command with scale 0.875 and delta −0.5. The marked row callers compare all 1,918 interior pixels in each selected row to that output.
