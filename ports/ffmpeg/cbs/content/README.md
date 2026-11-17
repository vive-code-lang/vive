# CBS unit content

[content.vive](content.vive) selects unit types from a codec's ordered list of
descriptors. An entry can name several unit types or an inclusive range. The
same Surface procedure handles new allocations, acquiring shared content, and
copying shared content for a writer. An exclusive writer keeps its existing
allocation.

A shallow copy initially contains its source's buffer handles. Surface clears
those handles before acquiring any references. A failed retain releases only
the references acquired by this copy, and the caller keeps its original
content. Complex unit types supply their own clone and finalizer through FFmpeg.
The codec library and the private format-library reader compile the same Surface
module with separate native symbols.

```sh
PYTHONPATH=ports/ffmpeg python3 -m cbs.content.build /tmp/cbs-content/link
python3 ports/ffmpeg/cbs/content/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Use the H.264 and AV1 metadata filters, H.264 and IVF demuxers, and H.264 and
MP4 muxers in both builds. Enable `--enable-libvive-cbs-content` for Surface.
The checker exercises each registered CBS instance, both descriptor byte orders,
a failed second retain after the first succeeded, and the lifetime of shared
and custom-cloned units. It compares a registered H.264 metadata rewrite and
AV1 encrypted MP4 output against upstream.
