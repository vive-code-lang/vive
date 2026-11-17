# Registered software video filters

The FFmpeg build options in the [video filter registry](../upstream/packages/video_filters.py) retain the public filter names, options and pad types. Each filter’s Surface procedures receive FFmpeg frame or link handles for the duration of the callback. The adapter supplies allocation, reference counting and publication. Pixel workers borrow planes with their actual stride, extent and byte order. Field selectors and flips can return views of the original allocation.

| Work | Registered filters |
| --- | --- |
| Select, combine or copy planes | `alphaextract`, `extractplanes`, `mergeplanes`, `shuffleplanes`, `swapuv`, `copy` |
| Transform frame geometry | `crop`, `hflip`, `vflip`, `setdar`, `setsar` |
| Interpret fields | `field`, `fieldorder`, `separatefields`, `weave`, `doubleweave`, `il` |
| Update frame properties | `setfield`, `setparams`, `setrange` |
| Route frames and timestamps | `split`, `asplit`, `interleave`, `ainterleave` |

For example, `extractplanes` negotiates the component masks and sizes, borrows the requested input planes, and copies planar or packed samples into each requested output. `mergeplanes` negotiates a format for each input, joins their frames using FFmpeg’s synchronization API, then writes each output plane using the selected input mapping. [Extraction](extractplanes/frame.vive) · [Merge](mergeplanes/frame.vive)

Build stock FFmpeg 8.1.1 and the [combined checked profile](../upstream/media_build.py). Run `python3 ports/ffmpeg/avfilter/video_check.py /path/to/stock/ffmpeg /path/to/checked/ffmpeg`. The driver compares whole NUT streams, including packet timestamps and stream headers, across packed, planar, high-bit-depth and audio inputs. Upstream FATE also supplies independent reference checks for alpha extraction, merge, shuffle, feedback with horizontal flip, field separation and weaving.
