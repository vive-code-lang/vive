# Normalized adaptive audio filters

`anlms` and `anlmf` learn a finite impulse response filter from paired input
and desired audio streams. Each channel retains its coefficients, sample
history and ring cursor across frames. The least-mean-fourth variant multiplies
the normalized update by the squared error. Both filters continue adapting
when their timeline is disabled and forward the original input during that
interval.

[frames.vive](frames.vive) selects the negotiated formats, pairs inputs,
allocates and reuses state, schedules independent channels and propagates
downstream status. FFmpeg 8.1.1 registers `anlms` for planar float. Its
`anlmf` registration also supports planar double. [samples.vive](samples.vive)
owns the feedback loop, coefficient updates, padding and output selection.

| Output mode | Sample emitted |
| --- | --- |
| `i` | input |
| `d` | desired |
| `o` | desired minus estimate |
| `n` | input minus estimate |
| `e` | estimate |

The workers share the [dot-product reduction](../../avutil/float_dsp/dot.vive)
and [multiply/accumulate operations](../../avutil/float_dsp/samples.vive)
with libavutil. At configuration, the filter uses FFmpeg's active CPU
features and scratch samples to select the corresponding reduction and
rounding behavior. On ARMv7, NEON coefficient updates use the vector unit's
fixed rounding mode. RISC-V vector reductions use the hardware reduction
tree. The native frame adapter exposes FFmpeg's allocated planes, thread
executor and link calls.

Build and compare the registered executables using the pinned FFmpeg 8.1.1
source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.adaptive.build stock --out /tmp/adaptive --archive ffmpeg.tar.gz
python3 -m avfilter.adaptive.build vive --out /tmp/adaptive --archive ffmpeg.tar.gz
python3 -m avfilter.adaptive.check /tmp/adaptive/stock /tmp/adaptive/vive
```

The comparison covers PCM bytes, FFmpeg frame checksums, precision
negotiation, option changes, adaptation during timeline bypass, frame ownership at EOF and
public filter graphs fed with different input frame sizes. Pass `--out DIR`
to retain the graph drivers and the first differing traces.
