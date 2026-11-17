# MOV stereoscopic video extensions

Surface reads and writes the stereoscopic video box (`st3d`), horizontal
field of view (`hfov`) and Apple's video extension container (`vexu`). Within
`vexu` it handles view packing, eye order, the primary eye, camera baseline and
horizontal disparity. Projection children use the MOV spherical reader and
writer selected by the build. FFmpeg supplies the input cursor, buffered
output, rational rescaling and owned stream metadata.

Enable `--enable-libvive-mov-stereo` on pinned FFmpeg. An independent
configuration can also enable `sphere-formats` and `sphere-mux` for the nested
projection. Run the same comparison against either configuration.

```sh
python3 ports/ffmpeg/avformat/mov_stereo/check.py STOCK VIVE --samples FATE_SAMPLES
```

The reader comparisons include multi-box updates, partial packets, rejected
allocation, reused stereo records and the cursor after each callback. Writer
comparisons cover supported layouts, omitted boxes, stereo flags, reversed
eyes and signed rational metadata. The public media check compares complete
remuxed files, stream side data and strictly decoded frame checksums.
