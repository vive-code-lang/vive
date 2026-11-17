# Audio companding

FFmpeg's `compand` adjusts each channel's gain from its recent amplitude.
`mcompand` splits the input into frequency bands, applies a separate envelope
and gain curve to each band, and adds them into the output.

Both filters use [curve.vive](curve.vive). It parses pairs of input and
output levels in decibels, joins collinear segments, constructs soft knees
at their intersections, and evaluates the resulting piecewise quadratic in
log space. The envelope advances at the requested attack or decay rate.
The two filters have different behavior exactly at the first curve point,
which the shared evaluator represents explicitly.

[Single-band setup](single_setup.vive) fills per-channel attack and decay
rates from the option lists. [Sample processing](samples.vive) can write in
place or buffer samples for lookahead. [Frame handling](single_frames.vive)
keeps the original timestamp in the direct path and produces a continuous
sample clock in the delayed path, including the final drain.

[Multiband setup](multi/setup.vive) configures each band from its option
string. The [crossover](multi/crossover.vive) keeps separate histories for the
low and high outputs. The [multiband sample loop](multi/samples.vive) tracks
the delayed samples and gain per band. [Frame handling](multi/frame.vive)
owns the reusable scratch frames and schedules splitting, compression and
summation in channel order.

The host adapters access the FFmpeg AVOption strings, channel planes and
frame allocator. Numeric fields accept the platform scanf syntax used by
FFmpeg. Surface owns the token boundaries, option decisions, transfer curve,
sample arithmetic and lookahead state.

Run the registered comparisons from the repository root with the pinned
FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.compand.build stock --out /tmp/compand --archive ffmpeg.tar.gz
python3 -m avfilter.compand.build vive --out /tmp/compand --archive ffmpeg.tar.gz
python3 -m avfilter.compand.check /tmp/compand/stock/ffmpeg /tmp/compand/vive/ffmpeg
python3 -m avfilter.compand.multi.check /tmp/compand/stock/ffmpeg /tmp/compand/vive/ffmpeg --native
python3 -m avfilter.compand.multi.check_crossover /tmp/compand/stock /tmp/compand/link/libvive_compand.a
make -C /tmp/compand/vive fate-filter-compand
```

The checks cover PCM, frame timestamps, byte-preserving unit gain, short and
multi-frame lookahead, multiple crossover bands, rejected options and native
graph behavior under all four rounding modes.
