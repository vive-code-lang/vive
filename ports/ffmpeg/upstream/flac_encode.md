# The registered FLAC encoder

Configure the pinned FFmpeg 8.1.1 build with `--enable-libvive-flac-encode` and use the ordinary `flac` AVCodec. The encoder takes packed S16 or S32 frames with one to eight channels. The negotiated depths are 16, 24 and experimental 32 bits. All compression levels, including the default, enter the same Surface encoder. [Registered build](flac_encode_build.py) · [Upstream integration](flac_encode.patch)

## From PCM to a packet

1. The settings module resolves the AVOptions into predictor, block, partition and channel settings. The channel worker separates the interleaved PCM, estimates each stereo assignment from second differences and removes common low bits. A 32-bit stereo difference occupies a 33-bit plane. [Settings](../flac/encode/settings.vive) · [Channels](../flac/encode/channels.vive)
2. Each channel selects a constant, verbatim, fixed or LPC subframe. The search compares residuals and Rice partitions using the selected compression profile. LPC supports Levinson and multipass Cholesky analysis. Coefficient rounding and reduction order affect the compressed bytes even when two encodings decode to identical samples. [Subframe selection](../flac/encode/model.vive) · [LPC analysis](../flac/encode/lpc.vive) · [Residuals](../flac/encode/residual.vive) · [Rice partitions](../flac/encode/rice.vive)
3. The packet controller reserves the resulting size, writes the header, subframes and both CRCs, updates the uncompressed sample digest, and publishes the packet. On flush it emits the final STREAMINFO, including the stream's total samples and MD5. AVCodec supplies the buffers, failure codes and timestamps through the host interface. [Packet controller](../flac/encode/frame.vive) · [Packet writer](../flac/encode/write.vive) · [Host interface](../flac/encode/frame_bridge.h)

The standalone frame encoder also provides a small fixed-predictor encoder. Its callers can select it directly. The registered build uses the predictor search above. [Standalone entry point](../flac_encode.vive)

## Compare against stock

Complete the [shared source and compiler setup](README.md#prepare-the-source-and-compiler), then run the following from the Vive root. The checker uses Python's `soundfile` package to decode the generated streams independently with libsndfile. It exercises the public encoder through seekable output and pipes, compares entire bitstreams and tests dispatch by substituting a refusing worker.

```sh
python3 -m venv .research-cache/ffmpeg/flac-check-env
. .research-cache/ffmpeg/flac-check-env/bin/activate
python3 -m pip install soundfile
OUT=.research-cache/ffmpeg/flac-wide-encoder-callback
python3 ports/ffmpeg/upstream/flac_encode_build.py --out "$OUT" --mode both
python3 ports/ffmpeg/upstream/flac_encode_check.py --out "$OUT" --sanitize --report "$OUT/check.json"
```

Pass `--samples DIR` for the upstream `audio-reference/` fixtures and `--xiph PATH` to decode the output with the Xiph FLAC command. [FATE samples](fate/README.md#add-the-official-samples)

The phase checks can also compare one decision at a time against FFmpeg. Use the flagged stock build supplied to each script. The residual check covers the signed limits, odd partitions and 33-bit side differences. The model check compares actual selected order, residuals, coefficients and encoded length. The writer accepts stock plans so that a packet mismatch can be traced to either planning or serialization. [Residual check](../flac/encode/check_residuals.py) · [LPC check](../lpc/lpc_check.py) · [Model check](../flac/encode/check_model.py) · [Writer check](../flac/encode/write_check.py)

FFmpeg 8.1.1 accepts `-min_prediction_order 0` with LPC enabled. The lower bound changes which positive orders the search visits. Surface preserves that schedule, scores positive LPC orders, and writes a selected zero predictor as a fixed-order-zero subframe. Stock can index the row before its coefficient matrix and emit a stream that loses samples. The public differential checks all six search methods with Levinson and Cholesky, compares whole streams whenever stock round-trips, and decodes every Surface stream with the stock decoder. Pass `--ubsan-stock` to instrument the pinned LPC source and reproduce the out-of-bounds access directly. [Public differential](../flac/encode/check_zero_order.py) · [Stock reproducer](../flac/encode/zero_order_ubsan.c)

The historical compact encoder produced different legal bitstreams in fourteen upstream FATE byte references. Its earlier size and speed figures describe that implementation. The registered stock-equivalent search requires its own performance measurements. [Historical encoder study](https://github.com/vive-code-lang/vive/blob/94d4da864ba10016b63108093d00daaaee185034/ports/ffmpeg/upstream/flac_encode.md) · [Historical combined FATE results](../results/combined/127e50cc-linux/README.md)

The registered port adapts FFmpeg's FLAC encoder by Justin Ruggles under LGPL 2.1 or later. Related Vive modules retain their own notices. [Notices](licenses) · [Pinned FLAC encoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/flacenc.c)
