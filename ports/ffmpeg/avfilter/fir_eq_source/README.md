# FFmpeg equalizer FIR source

The registered `afireqsrc` accepts FFmpeg 8.1.1's eighteen equalizer presets
and user-specified band frequencies and gains. [setup.vive](setup.vive) reads the
band lists, checks their lengths and initializes the transform buffers.
FFmpeg supplies its public preset table and option parser.

[response.vive](response.vive) interpolates the decibel curve with the linear
or cubic method, reflects it across the spectrum, and computes linear-phase
or minimum-phase coefficients. The minimum-phase path folds the cepstrum
before transforming it back. The linear-phase path preserves the zero endpoint
taps. FFmpeg supplies the AVTX transforms. Surface converts decibels with a binary64
scale and computes both components of each complex exponential in one native call.

The [finite FIR streamer](../fir_sources/stream.vive) owns frame sizing, PTS,
negotiation, delivery and EOF. `afirsrc` and `afireqsrc` can be enabled
independently in their shared FFmpeg translation unit.

Run from the repository root with the FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.fir_eq_source.build stock --out /tmp/afireqsrc --archive ffmpeg.tar.gz
python3 -m avfilter.fir_eq_source.build vive --out /tmp/afireqsrc --archive ffmpeg.tar.gz
python3 -m avfilter.fir_eq_source.check /tmp/afireqsrc/stock/ffmpeg /tmp/afireqsrc/vive/ffmpeg
nm -u /tmp/afireqsrc/vive/libavfilter/asrc_afirsrc.o | grep vive_
```

The comparison checks exact f32 PCM, frame sizes, PTS and refusals. It covers
all 72 combinations of named preset, interpolation and phase, custom and
repeated bands, non-power-of-two FFTs and the log floor at −100 dB.
