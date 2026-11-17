# Wavelet audio denoising

FFmpeg’s `afwtdn` accepts planar double audio. Surface owns the seven wavelet banks, their forward and inverse finite impulse response filters, and the overlap between consecutive blocks. The noise model profiles each band, estimates whether the current block is noise, and applies the requested threshold, softness and mix. The registered filter supports runtime profiling, option changes and timeline enablement.

The adapter borrows the original FFmpeg planes, allocates band storage with libavutil, and schedules each channel through libavfilter. The checked frame driver handles a partial final input, startup delay, timestamps and EOF padding. On a short tail the upstream filter can emit padding beyond the input duration. Comparisons use the stock filter’s emitted size and frame timestamps.

Build against the pinned FFmpeg archive from the repository root. Supply the same output directory to both builds.

```sh
export PYTHONPATH=ports/ffmpeg
python -m avfilter.wavelet_denoise.build stock --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
python -m avfilter.wavelet_denoise.build vive --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
python -m avfilter.wavelet_denoise.check "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg"
```

The comparison covers all wavelet families, odd and even block sizes, adaptive and captured profiles, multichannel audio, timeline and command changes, and held input frames under all four floating-point rounding modes.
