# Scaling contexts

The [constructor](cache.vive) supplies `sws_alloc_context`, the private child
builder, `sws_getContext` and `sws_getCachedContext`. A fresh handle receives
FFmpeg’s AVOption defaults and initialized warning flags before use.
The cache compares image geometry, formats, flags and two floating-point
parameters. A hit preserves any active frame. On a miss, the caller gives up
the old context even if its replacement cannot be allocated or initialized.

[Initialization](init.vive) admits formats, selects the default scaling algorithm
and initializes each slice. [Destruction](dispose.vive) releases those owners in
FFmpeg's order, including contexts left partially initialized by a failed call.
FFmpeg supplies public structures, allocator and frame ownership operations,
thread startup and the per-slice scaling machinery.

The [single-context constructor](single.vive) orders format admission, chroma geometry, sample storage, cascade selection and filter installation. It binds the row callbacks after both filter axes and the workspace have been initialized. Each failure follows the recovery rule of its stage. The constructor runs when the context, grid, cascade and filter-setup providers are enabled together. Inline-MMXEXT builds also use the fast-bilinear provider for segmented horizontal scaling.

The [colorspace setter and getter](colors.vive) handle range changes, adjustment
values and live pointers to coefficient tables. Converting between two YUV
matrices builds a two-stage RGB conversion on the smaller image grid. The
[fixed-point matrix builder](matrix.vive) supplies both scalar and packed
coefficients to the RGB input readers.

The differential exercises these APIs against FFmpeg 8.1.1, including live
table aliases, slice errors, allocation failures, owner release order and pixels
from a real scaling call. After building stock and checked FFmpeg, run

```sh
python3 ports/ffmpeg/swscale/context/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

Add `--sanitize` to instrument the caller and allocator redzones with ASan.
