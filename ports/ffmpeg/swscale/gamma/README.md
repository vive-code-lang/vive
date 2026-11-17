# Gamma-correct scaling

FFmpeg's gamma-aware resize passes work on RGBA64LE. `gamma.vive` maps the
three color channels through the supplied 65,536-entry table in place and
preserves alpha. The same pass runs the inverse and forward tables on opposite
sides of the resize. FFmpeg allocates the descriptor's private slot and lends
each line from the slice ring. Surface handles registration, allocation
failure, slice traversal and the sample transformation. The coefficient
generator belongs to libswscale's context initialization.

Run the stock and substituted public-library differential using the
[combined build](../../upstream/media_build.py) output at `$build`.

```sh
python3 ports/ffmpeg/swscale/gamma/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The test compares `sws_scale` and `sws_scale_frame` with gamma on and off
for bilinear and bicubic upscales and downscales. For a streamed gamma path,
stock's complete-frame call supplies the expected pixels and guards. Positive
slice counts must add up to the complete frame height. FFmpeg 8.1.1's legacy
dispatcher can emit uninitialized intermediate pixels and then reject the
following slice. A build using that dispatcher instead compares its slice
return codes and its independently rendered complete frame.
