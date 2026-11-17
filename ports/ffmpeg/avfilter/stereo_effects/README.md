# Stereo image filters

FFmpeg's `extrastereo` and `stereowiden` filters accept packed binary32 stereo. `haas` accepts packed binary64 stereo. The FFmpeg graph negotiates these formats, parses the options and supplies the input frame.

- [dsp.vive](dsp.vive) widens a pair around its midpoint, applies clipping, and carries StereoWiden's interleaved delay history across frames. Disabling StereoWiden copies the samples through and continues updating history. FFmpeg invokes ExtraStereo through its generic timeline bypass.
- [haas.vive](haas.vive) calculates the delay ring capacity, channel delays and pan coefficients, selects the middle signal, and mixes the two delayed signals. Each output sample uses the current middle sample when a delay is zero.
- [frame.vive](frame.vive) writes a unique input buffer in place. With a shared input, it requests a new buffer, processes it, releases the input and forwards the result. The [adapter](stereo_effects_adapter.h) supplies FFmpeg's frame and allocator operations and exposes sample buffers to the checked workers.

Run these commands from the repository root with the pinned FFmpeg 8.1.1 archive. Substituting any scratch directory for `/tmp/stereo` keeps the builds separate from the sources.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.stereo_effects.build stock --out /tmp/stereo --archive /path/to/ffmpeg.tar.gz
PYTHONPATH=ports/ffmpeg python3 -m avfilter.stereo_effects.build vive --out /tmp/stereo --archive /path/to/ffmpeg.tar.gz
python3 ports/ffmpeg/avfilter/stereo_effects/check.py /tmp/stereo/stock/ffmpeg /tmp/stereo/vive/ffmpeg
make -C /tmp/stereo/vive fate-filter-extrastereo
```
