# Dynamic audio smoothing

The registered `adynamicsmooth` filter keeps two filter-stage values and the previous input for each planar double channel. Surface computes the sensitivity-dependent cutoff, advances both stages and chooses the delivered sample. During a disabled interval it emits the original samples and continues advancing the same history. FFmpeg supplies the input, history and output planes, AVOption values and downstream link.

From the repository root, build the pinned upstream release and run the public FFmpeg and libavfilter comparisons.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.dynamic_smooth.build stock --out /tmp/dynamic-smooth --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.dynamic_smooth.build vive --out /tmp/dynamic-smooth --archive /path/to/ffmpeg.tar.gz
python3 -m avfilter.dynamic_smooth.check /tmp/dynamic-smooth/stock/ffmpeg /tmp/dynamic-smooth/vive/ffmpeg --native
```

The CLI compares exact PCM and frame timestamps across frame sizes, extended layouts, nonfinite inputs and commands. The linked check exercises the four native rounding modes, buffer sharing, ownership, allocation failure, metadata, and timeline transitions.
