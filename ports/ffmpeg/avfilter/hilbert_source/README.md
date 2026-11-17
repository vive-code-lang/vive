# Hilbert impulse source

[hilbert.vive](hilbert.vive) requires an odd number of taps, generates the
requested window and applies the Hilbert coefficient on each odd distance
from the midpoint. All even distances, including the midpoint, produce
positive zero. FFmpeg allocates and releases the coefficient array and owns
the output frames. The source shares [frame delivery](../fir_sources/stream.vive)
and the [window functions](../fir_sources/window.vive) with other FIR sources.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.hilbert_source.build stock --out /tmp/hilbert --archive ffmpeg.tar.gz
python3 -m avfilter.hilbert_source.build vive --out /tmp/hilbert --archive ffmpeg.tar.gz
python3 -m avfilter.hilbert_source.check /tmp/hilbert/stock/ffmpeg /tmp/hilbert/vive/ffmpeg
```

The registered checks compare binary32 coefficients and frame boundaries for
every FFmpeg window option, the default 22,051-tap impulse, short frames and
option or format refusal.
