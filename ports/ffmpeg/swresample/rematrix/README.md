# Channel mixing

The `libvive-swr` build routes `swr_build_matrix2`, custom matrix setup and the native `swr_convert` channel mixer through Surface. The FFmpeg adapter translates named or custom channel layouts into speaker numbers and borrows the original `AudioData` planes. FFmpeg owns the buffers, allocation and diagnostics.

[layout.vive](layout.vive) routes speakers, builds each coefficient row and normalizes it. [coefficients.vive](coefficients.vive) converts coefficients to their internal sample formats and identifies the input planes for each output. Center and LFE share the left row’s quantized weights in both stereo outputs. This matters when two nominally equal coefficients accumulated different rounding remainders.

Fixed-point coefficient preparation uses the [standard library’s native floating-to-integer conversion](../../../../core/std/native/float_to_int.vive). The host `lrintf` boundary preserves the result on ABIs with a narrower C `long` and handles exceptional conversions on machines without a matching instruction.

[driver.vive](driver.vive) handles silence, unity copies or aliases, ordinary weighted pairs, sparse folds and surround-to-stereo folding. The stereo outputs share their center/LFE sum before either writes to a reused plane. [samples.vive](samples.vive) accumulates each row before rounding or saturating. Its floating expressions use the caller’s rounding mode and let the native compiler select contraction. The packed fixed-point prefix enabled by FFmpeg’s x86 configuration has a different numerical contract from its scalar tail. Its shorter coefficients and rounding live in the same Surface sample routines.

Run the public API comparison after building the stock and Vive FFmpeg configurations described in the [resampler guide](../README.md).

```sh
python3 ports/ffmpeg/swresample/rematrix/check.py --build "$WORK"
```

The fixture links against each build’s `libswresample` and `libavutil`. It compares the complete public coefficient buffer, including untouched stride padding, and the actual planar output for all four internal sample formats. It exercises invalid and custom-ordered layouts, 22.2 fallback, Dolby/DPLII encoding, arbitrary matrices, overlapping planes, four rounding modes and allocation refusal followed by retry. A separate check runs 7.1-to-stereo pipe transcodes through both `ffmpeg` executables.

The Surface routines and registration patch derive from FFmpeg 8.1.1 `libswresample/rematrix.c` and `rematrix_template.c`, copyright 2011–2012 Michael Niedermayer. They retain LGPL-2.1-or-later. [Upstream source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswresample/rematrix.c) · [License](../../upstream/licenses/COPYING.LGPLv2.1)
