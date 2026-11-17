# Rubber Band audio filter

FFmpeg's registered `rubberband` filter delegates time stretching and pitch
shifting to the Rubber Band C API. The upstream `--enable-librubberband`
switch requires `--enable-gpl` and `rubberband >= 1.8.1` through pkg-config.
The checked host switch is `--enable-libvive-rubberband-host`. An SDK-free
build can include the checked archive and retain FFmpeg's LGPL mode.

[state.vive](state.vive) combines all eight option flags with the real-time
flag, manages stretcher replacement and computes the reciprocal tempo. A
successful runtime command updates both SDK scales and refreshes the number
of input samples the stretcher needs. FFmpeg parses the original AVOptions
and the SDK supplies its instance and planar-float processing calls.

[frames.vive](frames.vive) consumes the requested number of samples, tracks
the first PTS and advances the output clock by the number of samples actually
retrieved. An input block receives the final flag when FFmpeg acknowledges
EOF on that activation. The output EOF carries the last output frame's
start PTS. It also propagates downstream cancellation, allocation and
delivery errors. The [adapter](rubberband_adapter.h) projects FFmpeg frames
and calls the SDK.

Run the registered comparison with the SDK visible to pkg-config.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.audio_plugins.rubberband.build stock --out /tmp/rubberband --archive ffmpeg.tar.gz
python3 -m avfilter.audio_plugins.rubberband.build vive --out /tmp/rubberband --archive ffmpeg.tar.gz
python3 -m avfilter.audio_plugins.rubberband.check /tmp/rubberband/stock/ffmpeg /tmp/rubberband/vive/ffmpeg --work /tmp/rubberband/verify
cc -std=c11 -I/tmp/rubberband/link ports/ffmpeg/avfilter/audio_plugins/rubberband/host_test.c /tmp/rubberband/link/libvive_rubberband_host.a -o /tmp/rubberband/host-test
/tmp/rubberband/host-test
```

The comparison queries the installed SDK's initial sample demand and tests
stream lengths on both sides of that boundary. Seeded mono, stereo and
three-channel audio cover tempo, pitch, all named option families, runtime
commands, time-base rounding, discontinuities and downstream trimming.
The native runs used Rubber Band 4.0.0 with vDSP and its built-in resampler.
[Qualification receipt](qualification.json)
