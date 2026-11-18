# Adaptive affine projection

FFmpeg’s `aap` learns filter coefficients from paired input and desired audio. The filter order controls the length of its FIR history. The projection size controls how many recent input and error samples contribute to each coefficient update. Each channel keeps its own state in planar float or double.

[The sample worker](samples.vive) maintains the three circular histories, forms a symmetric Gram matrix, adds regularization to its diagonal and computes the projected update. The forward FIR estimate uses the shared libavutil dot product for FFmpeg’s active CPU configuration. The output modes select the input, desired signal, estimate, or the error relative to either input. Timeline bypass outputs the source while continuing to adapt.

[The matrix solver](matrix.vive) performs LU decomposition with partial pivoting followed by forward and backward substitution. FFmpeg rebuilds each sample’s matrix in physical row order, but its pivoted row pointers persist across samples. The Surface solver represents that state as integer row indices. If a pivot falls below the filter’s single-precision tolerance, the solver continues with the partial factorization as upstream does.

[The frame module](frames.vive) sizes and releases channel state. The [shared paired-input scheduler](../paired_frames.vive) handles frame matching, timing and EOF. The native adapter supplies borrowed FFmpeg planes and the configured CPU feature mask.

Build and compare the registered executables from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.affine_projection.build stock --out /tmp/aap --archive ffmpeg.tar.gz
python3 -m avfilter.affine_projection.build vive --out /tmp/aap --archive ffmpeg.tar.gz
python3 -m avfilter.affine_projection.check /tmp/aap/stock /tmp/aap/vive --out /tmp/aap/qualify
```
