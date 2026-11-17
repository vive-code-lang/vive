# libswscale filter construction

FFmpeg calls these Surface procedures when a public scaling context needs
horizontal or vertical filter coefficients. Each axis supplies source and
output sizes, a 16.16 increment, the two chroma positions, kernel parameters
and optional client filter vectors.

1. [Axis construction](axis.vive) finds each output sample's first source
   pixel, builds the raw coefficient row and applies a client source vector.
   FFmpeg 8.1.1 uses the destination vector's length to adjust support and
   phase. It never reads that vector's coefficients.
2. [Filter kernels](kernel.vive) implement point, fast bilinear, bilinear,
   bicubic, area, Gaussian, experimental cosine, sinc, Lanczos and spline.
   Bicublin chooses bicubic for luma and bilinear for chroma. The
   [integer cubic and linear kernels](fixed.vive) also serve the standalone
   packed-image resizer. Transcendental functions call the system math
   library used by the FFmpeg build.
3. [Reduction](reduce.vive) trims low-magnitude taps while keeping source
   positions monotonic, aligns for the downstream filter, folds out-of-image
   taps onto the nearest input pixel, and quantizes with carried rounding
   error. One scratch row suffices for folding. The constructor repeats the
   last row and position three times for native callers that read ahead.

The FFmpeg adapter owns buffer allocation, CPU capability queries, cascade
requests and logging. The returned buffers use FFmpeg's original layout and
deallocator. The public vector-construction API and the graph that chooses
between direct and cascaded scaling are separate from axis construction.

Build stock and Vive with [the combined media builder](../../upstream/media_build.py).
Given its output directory in `$build`, compare the checked and stock
contexts with

```sh
python3 ports/ffmpeg/swscale/filter_plan/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The checker compares the context initialization result, cascade structure
and every coefficient and position in the four luma and chroma tables,
including padding. It exercises every public algorithm with scalar and
native dispatch, signed and zero source vectors, even-length destination
vectors, different chroma origins and invalid Lanczos support.

On x86 the checked horizontal worker reads row-major coefficients. When
stock chooses a shuffled SIMD layout, the probe applies FFmpeg's own shuffle
to a copy of the checked table before comparing it. The live context keeps
its original representation.
