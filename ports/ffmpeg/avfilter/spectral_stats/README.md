# Audio spectral statistics

FFmpeg's `aspectralstats` passes the audio samples through and adds up to 13 measurements per channel to each frame's metadata. For example, `aspectralstats=measure=variance+flux` reports the variance of the current spectrum and its change since the previous frame.

[frame.vive](frame.vive) schedules each hop, preserves frame properties, and forwards the frame after all channel jobs finish. The filter reuses a writable input and allocates a copy when a caller retains the input. [spectrum.vive](spectrum.vive) applies the selected window, prepares the complex input for FFmpeg's AVTX transform, and computes the magnitude of each positive-frequency bin below Nyquist. [metrics.vive](metrics.vive) computes the selected statistics and their prerequisites. Only requested measurements appear in the output dictionary.

Build the registered filter and compare it with stock FFmpeg using the pinned source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.spectral_stats.build stock --out /tmp/spectral-stats --archive ffmpeg.tar.gz
python3 -m avfilter.spectral_stats.build vive --out /tmp/spectral-stats --archive ffmpeg.tar.gz
python3 -m avfilter.spectral_stats.check /tmp/spectral-stats/stock/ffmpeg /tmp/spectral-stats/vive/ffmpeg --native
```

The CLI comparison checks PCM, frame boundaries and the exact metadata strings. The linked graph comparison also checks timestamps, retained input metadata, output buffer ownership and all four caller rounding modes.
