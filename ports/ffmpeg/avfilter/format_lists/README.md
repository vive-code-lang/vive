# Filter format lists

`--enable-libvive-filter-format-lists` uses checked Surface in FFmpeg’s
format, sample format, pixel format and channel layout constructors. The
workers enumerate pixel descriptors and sample formats, append values, copy
custom channel layouts, and track the addresses of references to each list.
A failed append or reference allocation follows FFmpeg’s original ownership
rules, including removal of a registered caller’s reference. [Checked list operations](lists.vive)

The adapter provides typed structure and array access, FFmpeg allocation and
channel-layout operations, and the original function entry points. The native
archive links into libavfilter through the registered package. [FFmpeg adapter](filter_format_lists_api.h)

With the stock and selected FFmpeg build directories, run the original
entry points and compare the selected imports, lists, reference changes,
allocation failures, graph negotiations and first audio/video frames.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.format_lists.check "$stock" "$selected"
```
