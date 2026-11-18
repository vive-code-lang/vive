# VP6

The VP6, VP6F and VP6A decoders share one Surface packet-header reader. It selects the key- or inter-frame state, handles version and filter fields, publishes a resize at the same stage as FFmpeg, and selects the primary range reader, secondary range reader or Huffman-coded coefficient partition. The eight accessible header bytes and the logical payload length are separate because a short VP6A color partition can be followed immediately by alpha data. [Packet header](header.vive) · [Common range reader](../vpx_range/README.md)

Surface also owns the model updates, motion filtering and run/level coefficient decoding behind the original registered callbacks. FFmpeg retains the AVCodec context and frame buffers. [Models and filtering](models/)

```sh
python3 ports/ffmpeg/vp6/check.py --stock "$BUILD/stock" --vive "$BUILD/vive" \
  --samples "$FATE_SAMPLES" --work /tmp/check-vp6
```

The public probe compares complete pixel output, state and held references across ordinary, interlaced, alpha and malformed packet histories. The inputs include AVI, Flash and Electronic Arts media from the upstream FATE suite. [FFmpeg AVCodec probe](../../../benchmarks/studies/ffmpeg/reservation_products/video/vp6/registered.c)
