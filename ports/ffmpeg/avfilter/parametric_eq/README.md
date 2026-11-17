# Parametric equalizer

FFmpeg's `anequalizer` applies a sequence of fourth-order Butterworth, Chebyshev I or Chebyshev II bands to planar double audio. Surface parses the band list and live `change` commands, designs the sections and keeps each channel's delay history. An optional second output shows the combined frequency response of each channel as RGBA video. A retune updates the coefficients and the curve while preserving the section histories.

FFmpeg supplies AVOptions, channel negotiation, frame allocation, slice scheduling, timestamps and color parsing. The numeric scanner calls the host's `scanf` conversion for one field, preserving its floating-point syntax. Surface owns the separators, defaults, band selection and rejection rules.

FFmpeg 8.1.1 has two bugs in the response output. It applies the video format to the audio input, so a pristine binary rejects every `curves=1` graph. After that is fixed, retuning writes into the backing buffer of frames that the filter has already sent. [The shared native correction](response-format.patch) restricts RGBA to the video pad and makes the retained frame writable before repainting. The stock comparison uses the original C raster with both fixes.

Run the comparison from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.parametric_eq.build stock --archive /path/to/ffmpeg.tar.gz --out /tmp/eq
python3 -m avfilter.parametric_eq.build vive --archive /path/to/ffmpeg.tar.gz --out /tmp/eq
make -C /tmp/eq/stock tests/data/asynth-44100-2.wav
python3 -m avfilter.parametric_eq.check /tmp/eq/stock/ffmpeg /tmp/eq/vive/ffmpeg \
    --fate-source /tmp/eq/src-stock --fate-wav /tmp/eq/stock/tests/data/asynth-44100-2.wav
```

The comparison verifies PCM and RGBA bytes, frame records, accepted and refused commands, and the upstream `fate-filter-anequalizer` reference. Add `--scalar` for FFmpeg's scalar CPU profile or `--recording` for a stereo PCM WAV recording.

To compare each coefficient and delay cell with the C worker directly, export the two checked roots into a scratch directory:

```sh
python3 -m avfilter.parametric_eq.check_sections /tmp/eq/src-stock /tmp/eq/stock \
    /tmp/eq/sections core/runtime /tmp/eq/section-check --native core/.lake/build/bin/nativeC
```
