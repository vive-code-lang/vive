# ReplayGain scanner

FFmpeg's `replaygain` forwards its original stereo float frames and reports
the track gain and peak when the input ends. It analyzes 50 ms windows at
20 sample rates from 8 kHz through 192 kHz.

[analysis.vive](analysis.vive) runs the tenth-order Yule filter followed by
the second-order Butterworth filter. Both use the same stereo recurrence
with the [coefficients for the negotiated rate](coefficients.vive). Each
section retains its preceding input and output samples and clears a quiet
history at frame entry. The scanner groups filtered stereo power into
centibel bins and derives the reported gain from the loudest five percent.

The checked conversion of each window level uses the platform's signed
rounding instruction. This matters for nonfinite inputs: the original Linux
and macOS workers can select different histogram bins for a positive infinite
window level. The [registered frame path](frame.vive) preserves the caller's
AVFrame, uses an FFmpeg audio buffer for the two filter passes, exports the
running peak and publishes the final gain.

Build both variants from the pinned FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.replaygain.build stock --out /tmp/replaygain --archive ffmpeg.tar.gz
python3 -m avfilter.replaygain.build vive --out /tmp/replaygain --archive ffmpeg.tar.gz
python3 -m avfilter.replaygain.check /tmp/replaygain/stock/ffmpeg /tmp/replaygain/vive/ffmpeg
```

The suite checks PCM identity, timestamps and EOF reports for all supported
rates. A live graph observes frame ownership, published AVOptions and the
histogram, including high population counts, under all four rounding modes.
