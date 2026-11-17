# Frequency and phase shifting

FFmpeg's `afreqshift` changes frequency in hertz. Its `aphaseshift` rotates phase by a fraction of π. Both split each sample into two quadrature signals using a pair of allpass cascades. Surface computes the elliptic coefficients, maintains the delay at each stage and combines the two signals. A fixed phase uses the same projection throughout a plane. A frequency shift derives the angle from the absolute sample position.

Both filters accept planar float and double PCM. Changing the order rebuilds the coefficients and preserves both delay lines. The frame code partitions channels among FFmpeg's slice workers and advances the shared clock once per processed frame. FFmpeg supplies AVOptions, format negotiation, AVFrames, timeline bypass and thread dispatch.

Build the stock and selected filters from the same FFmpeg archive and compare their output:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.frequency_shift.build stock --archive /path/to/ffmpeg.tar.gz --out /tmp/shifters
python3 -m avfilter.frequency_shift.build vive --archive /path/to/ffmpeg.tar.gz --out /tmp/shifters
python3 -m avfilter.frequency_shift.check /tmp/shifters/stock/ffmpeg /tmp/shifters/vive/ffmpeg
python3 -m avfilter.frequency_shift.check_state /tmp/shifters/src-stock /tmp/shifters/stock /tmp/shifters/link core/runtime /tmp/shifters/state
```

The public comparison accepts `--wav` for a stereo 16-bit PCM recording and `--scalar` for FFmpeg's `-cpuflags 0` mode. It covers writable and retained frames, changing options, timeline bypass, multichannel input, exceptional samples and format refusals. The separate upstream oracle compares coefficient tables at every order and samples the frequency clock on either side of the float and double integer-precision boundaries.
