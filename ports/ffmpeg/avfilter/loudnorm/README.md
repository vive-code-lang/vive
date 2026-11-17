# EBU R128 loudness normalization

FFmpeg's `loudnorm` supports two ways to reach a loudness target. Given
suitable measurements from an earlier pass, it applies one gain at the
input sample rate. Otherwise, it negotiates 192 kHz audio, tracks recent
loudness and applies a true-peak limiter. A clip shorter than the initial
three-second window uses one gain computed from that clip.

[control.vive](control.vive) decides which mode to use, computes the initial
gain, smooths successive gains with a Gaussian window and adjusts them
against the loudness and range targets. [windows.vive](windows.vive) holds
three seconds of incoming samples and fills the 210 ms limiter lookahead.
[peak.vive](peak.vive) finds peaks across all channels and runs the attack,
sustain and release envelope. [render.vive](render.vive) applies those steps
to the initial window, each 100 ms hop and the final drain.

[frame.vive](frame.vive) owns frame custody, timestamps, sample requests and
EOF. [report.vive](report.vive) computes the displayed levels and target
offset. FFmpeg's EBU R128 analyzer supplies integrated loudness, short-term
loudness, range, relative threshold and per-channel sample peaks. The host
also supplies AVFrames, link negotiation, logging and file I/O.

Use the pinned FFmpeg 8.1.1 source archive from the repository root.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.loudnorm.build stock --out /tmp/loudnorm --archive ffmpeg.tar.gz
python3 -m avfilter.loudnorm.build vive --out /tmp/loudnorm --archive ffmpeg.tar.gz
python3 -m avfilter.loudnorm.check /tmp/loudnorm/stock/ffmpeg /tmp/loudnorm/vive/ffmpeg
python3 -m avfilter.loudnorm.check_peak /tmp/loudnorm/stock
```

The check compares the registered filters' PCM, frame clocks, JSON and
summary reports, output files and diagnostics. It exercises a measured
second pass, short and silent inputs, multichannel peaks, quiet-to-loud
transitions and all four host rounding modes. The peak fixture runs the
compiled stock attack and release envelopes beside the checked kernel across
a ring wrap, where directed rounding can change the result by one ULP.
