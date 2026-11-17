# Dialogue enhancement

FFmpeg negotiates planar stereo float or double input and three-channel surround output. The [Surface spectral processor](spectrum.vive) delays the original left and right channels by three hops. It estimates a center signal from the sum and difference of their spectra, uses spectral flux to smooth the voice gain, and overlap-adds the center channel. The [frame driver](frame.vive) consumes one hop at a time and propagates the upstream end timestamp after the final short hop.

The [native adapter](dialoguenhance_adapter.h) supplies FFmpeg's AVFrame allocation and delivery, AVTX forward and inverse real transforms, and the platform sine and hypotenuse functions. Frame properties and runtime option changes use the registered FFmpeg filter interface.

Run these commands from the repository root with the pinned FFmpeg 8.1.1 archive. The optional `--recording` argument to the comparison accepts a stereo signed-16-bit PCM WAV, including FATE's `audio-reference/luckynight_2ch_44kHz_s16.wav`.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.dialoguenhance.build stock --archive /path/to/ffmpeg.tar.gz --out /tmp/dialogue
PYTHONPATH=ports/ffmpeg python3 -m avfilter.dialoguenhance.build vive --archive /path/to/ffmpeg.tar.gz --out /tmp/dialogue
python3 ports/ffmpeg/avfilter/dialoguenhance/check.py /tmp/dialogue/stock/ffmpeg /tmp/dialogue/vive/ffmpeg
cc ports/ffmpeg/avfilter/dialoguenhance/check_frame.c /tmp/dialogue/link/libvive_dialoguenhance.a -o /tmp/dialogue/check_frame
/tmp/dialogue/check_frame
```
