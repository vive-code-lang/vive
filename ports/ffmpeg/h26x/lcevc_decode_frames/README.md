# LCEVC frame allocation

[frames.vive](frames.vive) controls when a software decoder opens an enhancement
context, saves the base picture dimensions, and requests buffers at the enhanced
resolution. The base decoder writes its own dimensions. A reference attached
to the frame keeps the enhancement context and output alive until post-processing.
The Surface procedures also propagate worker state and release the context.
FFmpeg supplies its native frame allocator, side data, reference types and
callbacks. The external LCEVC SDK supplies reconstruction.

Enable `--enable-libvive-lcevc-decode-frames` in the candidate. With
`--enable-liblcevc-dec`, both builds need the SDK headers, library and CPU
pipeline. Without the SDK this provider adds no call to the generic decoder.
The [runtime package](../lcevc_runtime/) includes the native configure dependency
that lets the SDK link without enabling an unrelated metadata filter.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.lcevc_decode_frames.build /tmp/lcevc-frames/link
python3 ports/ffmpeg/h26x/lcevc_decode_frames/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES/lcevc" --without-sdk-build "$PLAIN_BUILD" --planes
```

The checker drives the real buffer API with two coded access-unit collections.
It compares the dimensions given to both allocator calls, refusal paths, retries,
context creation and worker synchronization. It compares frame CRCs for six transport
streams. With the rawvideo muxer and `--planes`, it also compares the decoded
plane bytes directly. Three carry enhancement in-band.
The three dual-track base streams require explicit track grouping to apply their
enhancement. To compare dithered pixels reproducibly, the [SDK test helper](../tests/lcevc_sdk.py)
sets a fixed SDK seed in both test executables and the runner supplies nonzero
timestamps. Shipping builds use the normal SDK configuration.
