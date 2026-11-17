# Scaler input conversion

FFmpeg's software scaler converts a source row into working luma, chroma and
alpha samples before it resizes the image. The `swscale-input` package builds
every input conversion from Surface. FFmpeg 8.1.1 selects the callbacks
for each pixel format after initializing the other CPU-specific stages, so
ordinary native CPU dispatch uses the checked input rows.

* [unpack.vive](unpack.vive) reads packed, planar and semiplanar fields in
  either byte order. It also expands palette entries and the private
  monochrome edge samples that the horizontal filter can read.
* [matrix.vive](matrix.vive) applies the coefficients supplied by the scaling
  context. Full-width and half-width chroma share the matrix computation.
  Integer, floating and bit-packed inputs retain their own rounding rules.
* [float.vive](float.vive) widens binary16, scales binary32 channels in the
  caller's rounding mode, and produces libswscale's 16-bit working sample.

The C headers bind FFmpeg's existing row-pointer ABI, channel order and
pixel-format table to those workers. The enabled build of
`libswscale/input.o` imports the six Surface exports. The disabled build
compiles the stock callbacks.

After building both variants with [media_build.py](../../upstream/media_build.py),
run

```sh
python3 ports/ffmpeg/swscale/input/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The private callback comparison exercises all formats for which the pinned
registry selects an input conversion. It compares intermediate samples before
later filters can clamp or mask differences. Floating cases include every
binary16 encoding and binary32 neighbors around all 65,535 unsigned 16-bit
rounding boundaries, under four rounding modes. The public comparison runs
`sws_scale` in separately linked stock and Vive executables, with both scalar
and native CPU dispatch, and compares return values and full destination buffers.

On x86, FFmpeg 8.1.1 aborts in native horizontal scaling of the two YAF32
formats. Their input callback has converted the gray and alpha channels to
16-bit samples, but the scaler still sees the 32-bit source depth.
[float-depth.patch](float-depth.patch) makes the planner use the working
depth for floating input and retains its unscaled shortcuts. The checker
records the original stock failure, rebuilds that one C object with its
original compile flags, and compares the affected frames against the corrected
native C control. Use `--float-stock DIR` to reuse a control already built
with that patch.

On the Apple M5 Max and the Linux Xeon, each run compared 16,400 callback
rows across 174 formats, 1,048,564 floating boundary samples and 2,990 public
frames across 167 supported input formats. M5 matched unmodified stock for
all public frames. For the 18 native YAF32 frames on the Xeon, unmodified
stock aborted on the first resize of each byte order. The C control with
only the working-depth fix matched the Surface results. These are functional
comparisons.

The FFmpeg input routines are copyright 2001–2012 Michael Niedermayer and
licensed under LGPL-2.1-or-later.
