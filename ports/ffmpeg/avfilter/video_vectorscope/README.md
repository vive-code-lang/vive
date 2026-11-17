# FFmpeg video vectorscope

The `video-vectorscope` provider installs checked Surface workers in the original
`libavfilter/vf_vectorscope.c` caller. They negotiate formats, choose source and
display planes, project all six modes, retain peak history, outline instantaneous
and accumulated envelopes, tint alpha-bearing or opaque output, and render the
three graticules with CGA labels. FFmpeg owns AVFrame storage, format descriptors,
font data, and the filter links.

Run `python3 check.py STOCK_FFMPEG SELECTED_FFMPEG --samples FATE_SAMPLES` to
compare complete raw frames. The cases cover 8-, 9-, 10-, and 12-bit planar data,
subsampling, negative strides, coincident axes, runtime commands and decoded
`filter/cropdetect.mp4` frames. FFmpeg 8.1.1 also ships six
`fate-filter-vectorscope_*` cases.
