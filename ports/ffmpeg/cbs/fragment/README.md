# Coded-bitstream fragments

[rows.vive](rows.vive) maintains the ordered units in a fragment. It chooses
the insertion position and growth, retains or adopts each input, releases
partially acquired storage on failure, and walks discarded units in reverse.
Reset retains the unit array for reuse. Free releases it. FFmpeg supplies its
allocator, reference counters, typed unit layout and per-codec discard callback.

Libavcodec and libavformat each have their own CBS instance. Both compile the
same Surface procedures with the native names of the owning library.

```sh
PYTHONPATH=ports/ffmpeg python3 -m cbs.fragment.build /tmp/cbs-fragment/link
python3 ports/ffmpeg/cbs/fragment/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable `h264_metadata`, `av1_metadata`, H.264/IVF/raw AV1 and the MP4 muxer in
both builds. Enable `--enable-libvive-cbs-fragment` in the Surface build.
The checker exercises ordered insertions and removals, refused allocations,
retained and adopted buffers, fragment reuse, and finalizers. It also runs two
registered bitstream filters and the private AV1 reader used for encrypted MP4.
