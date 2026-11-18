# Scaler color management

FFmpeg's frame graph uses a 3D table to convert between color encodings and display gamuts. Enable `--enable-libvive-swscale-color-lut` in the registered build to run both table construction and application in Surface.

- `route.vive` chooses when a gamut check can avoid a conversion and when frame metadata requires a separate tone curve.
- `generate.vive` partitions the RGB and IPT cubes into independent slice jobs. Static maps compose the input transform, tone map and rendering intent at each RGB vertex. Dynamic maps keep light intensity in a separate curve that FFmpeg can refresh each frame.
- `gamut.vive` implements native binary32 RGB, LMS and IPT conversion, the perceptual quantizer, the four rendering intents, and the searches for a gamut boundary and its most saturated color.
- `tone.vive` computes the brightness-dependent knee, evaluates and samples each intent's curve, and quantizes the resulting channels.
- `apply.vive` interpolates a tetrahedron in the input cube. Dynamic maps then interpolate the intensity curve and the output cube. It copies alpha and leaves destination padding untouched.

The FFmpeg adapter lends each worker its input tables and its own output band, and preserves the native RGBA16 pixel layout. Libavutil supplies its selected double-precision transfer-function callback. Enable the adjacent `--enable-libvive-csp` provider to run that callback in Surface as well. FFmpeg also owns frame metadata, allocation, static chromaticity tables and the slice-thread pool.

Run the direct stock comparison against two independently configured FFmpeg 8.1.1 builds. The stock build supplies its own scaler, color-management code and transfer functions.

```sh
python3 ports/ffmpeg/swscale/color_lut/check.py \
  --stock /path/to/stock-build --vive /path/to/registered-build \
  --link /path/to/registered-libraries --out /tmp/vive-color-test
```

The comparison covers all four intents in static and split cubes, frame-peak updates, color-map admission and invalid formats. A separate cube with random vertices exercises interpolation on out-of-place and in-place buffers in both row orientations. The public comparison reuses a three-thread `SwsContext` to convert PQ/BT.2020 AVFrames to BT.709 with and without HDR10+ metadata. These checks compare output; they do not measure runtime.
