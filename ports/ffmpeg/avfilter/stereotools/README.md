# StereoTools

The registered FFmpeg filter accepts interleaved, binary64 stereo audio.
The Surface plan computes balance and panning gains, phase rotation, and
delay offsets when the link or an option changes. The sample loop implements
all eleven stereo modes and maintains the delay line while timeline bypass
forwards the original samples. It shares frame allocation and delivery with
the other checked stereo image filters.

FFmpeg retains option parsing, format negotiation and the AVFrame ABI. The
processor uses the host math library for arctangent, sine and cosine.
The shared stereo frame provider is selected by the build.

From the repository root, build and compare the two registered executables:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.stereotools.build stock --archive /path/to/ffmpeg.tar.gz --out /tmp/stereotools
python3 -m avfilter.stereotools.build vive --archive /path/to/ffmpeg.tar.gz --out /tmp/stereotools
python3 -m avfilter.stereotools.check /tmp/stereotools/stock/ffmpeg /tmp/stereotools/vive/ffmpeg \
  --fate /path/to/fate-suite/audio-reference/luckynight_2ch_44kHz_s16.wav \
  /tmp/stereotools/src-stock/tests/ref/fate/filter-stereotools
```
