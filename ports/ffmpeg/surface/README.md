# A Surface-authored PNG predictor

`paeth.vive` expresses the predictor using an octet domain (0–255) and a distance domain (0–510). The distance bound covers the sums of two octets, and each subtraction reads as a subtraction between ordered nonnegative values. Ties prefer the left, upper and upper-left bytes in that order.

The published `emit-core-export` frontend can compile this module once and accept runtime arguments. FFmpeg’s PNG and APNG decoders called it 7,774 times on ordinary and Adam7 rows. A matched direct Core implementation and stock FFmpeg agreed on every byte triple. [Registered decoder, domains and source-token comparison](runtime.md)

The scalar-0 test builds one real two-pixel-wide PNG carrying 45 predictor inputs and decodes it with unmodified FFmpeg. It then checks those 45 observations and three invalid domain inputs in the Surface-to-Core interpreter and separately built native executables. Both backends matched each expected byte or trap. Inputs to this scalar-0 route are bound at emission. The measured work is a scalar predictor; the independent C11/Core source-token pilot implements a complete row. [Source](paeth.vive) · [Per-case receipt](scalar-0.json) · [Separate whole-row pilot](../authoring/paeth/README.md)

```sh
(cd core && lake build surfaceCompiler)
python3 ports/ffmpeg/surface/check.py --ffmpeg "$STOCK_FFMPEG" \
  --source-revision "$(git rev-parse HEAD)"
```

Use a stock FFmpeg 8.1.1 build with its PNG decoder, image2pipe demuxer and rawvideo encoder. The committed scalar receipt uses the Vive sources and test driver at `14940d7`.

The source check requires `--ffmpeg` pointing to the pinned stock executable and `--source-revision` identifying the checked-out Vive source. Save a new report under `/tmp` rather than replacing the retained scalar-0 receipt.
