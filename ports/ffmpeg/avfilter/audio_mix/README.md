# Audio multiply and weighted mix

`amultiply` pairs available samples from two input links and multiplies
corresponding channels. [Its activation procedure](multiply_activate.vive)
decides when to consume, hold or request frames, forwards statuses, and gives
the output the first input's timestamps. [Its sample kernel](multiply.vive)
works at the negotiated binary32 or binary64 precision. Interleaved audio
uses one plane. Planar audio uses one plane per channel.

`amix` accepts one or more inputs. [The scheduler](amix.vive) selects the
output size from the first input's pending frame or from the remaining
inputs' buffered samples. It drains inputs according to `duration` and tracks
their timestamps across partial frames. [Option handling](amix_options.vive)
expands repeated weights and applies runtime changes.
[The sample procedures](amix_samples.vive) update each input's scale over
the configured dropout interval and accumulate weighted samples.

The C adapters expose FFmpeg's negotiated formats, planes, FIFO storage,
frame allocation, framework callbacks and status codes. FFmpeg selects its
floating-point DSP at runtime. To reproduce its rounding, the mix adapter
queries the selected multiply-add operation once with values that distinguish
fused from split arithmetic. Surface performs the sample calculations.

Build both registered executables from the repository root, with
`ffmpeg.tar.gz` pointing to the pinned FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.audio_mix.build stock --out /tmp/audio-mix --archive ffmpeg.tar.gz
python3 -m avfilter.audio_mix.build vive --out /tmp/audio-mix --archive ffmpeg.tar.gz
python3 -m avfilter.audio_mix.check /tmp/audio-mix/stock/ffmpeg /tmp/audio-mix/vive/ffmpeg
python3 -m avfilter.audio_mix.qualify /tmp/audio-mix/stock /tmp/audio-mix/vive --out /tmp/audio-mix/qualify
cc ports/ffmpeg/avfilter/audio_mix/check_activate.c /tmp/audio-mix/link/libvive_audio_mix.a -o /tmp/audio-mix/check-activate
/tmp/audio-mix/check-activate
```

The command-line comparisons cover packed and planar float and double samples,
extended channel planes, stream lengths, option changes and incompatible
formats. They repartition the final output to compare FRAMECRC records across
independent file-demux threads. The libavfilter driver feeds real buffer
sources in a fixed order and compares each delivered frame, including its
original boundaries, timestamps, samples and delivery turn. It runs with
FFmpeg's normal and disabled CPU dispatch. The activation test injects allocation,
consumption and downstream errors to exercise pending-frame ownership.
