# Fast bilinear scaling

FFmpeg calls the same Surface worker for its portable fast luma and chroma
filters. The fractional luma weights sum to 128. The chroma weights sum to
127, except in the replicated tail. The forward 16.16 phase wraps as an
unsigned 32-bit word. The original tail correction uses a signed 32-bit
product, which matters after the cursor reaches sample 32,768.

The little-endian PowerPC VSX worker gathers sixteen output pixels from
each input group. Its luma weights multiply a signed eight-bit sample
difference. The selected luma and chroma callbacks retain the complete
sixteen-lane store, including the final padded group.

At source width 32,769 and destination width 65,538, the last interpolated
pixel depends on FFmpeg's readable plane padding. The worker preserves this
behavior. At destination width 2,050,128, the same source can make the stock
scalar scaler read the seventeenth byte past the active row. FFmpeg accepts
these dimensions and its `AVFrame` contract requires 16 bytes. When a
sample falls beyond those bytes, Surface extends the last image sample.

Run the public-library comparisons using the [combined build](../../upstream/media_build.py)
output at `$build`.

```sh
python3 ports/ffmpeg/swscale/fast_bilinear/check.py \
  --stock "$build/stock" --vive "$build/vive" --link "$build/link"
```

The checker exercises `sws_scale`, `sws_scale_frame` and the two original
portable callbacks. The direct cases include one-pixel input and rows that
cross both the signed and unsigned fixed-point boundaries. A protected-page
case reproduces the stock access with a minimally padded input and checks
the Surface output.

The x86 MMXEXT choice uses a checked segmented worker. Each of the eight
luma or four chroma segments reuses the same seven-bit tap weights and
starts at the previous segment’s integer advance. This preserves the
original rounding at segment boundaries without allocating executable code.
FFmpeg still selects its normal bilinear filter for narrow public inputs.

At large widths the segmented worker can need bytes beyond the raw API’s
16-byte input pad. It uses the actual `AVBufferRef` extent when available
and extends the final supplied byte if the interpolation reaches farther.
The corrected trailing run still uses the last visible pixel. The Xeon
test calls both installed workers directly and compares whole luma and
chroma rows with separately backed stock inputs at five padding boundaries.
