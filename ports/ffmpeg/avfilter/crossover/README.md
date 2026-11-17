# Audio crossover

The registered `acrossover` filter splits planar binary32 or binary64 audio into as many as 17 frequency bands. Each split applies a Linkwitz–Riley low-pass and high-pass pair. Earlier low bands pass through the later all-pass sections to keep the output phases aligned. The filter supports every even order from 2 through 20.

[Options and output pads](options.vive) parses frequency and gain lists, including dB gains, and negotiates sample precision. [Coefficients](coefficients.vive) sizes the per-channel delay storage and prepares each active section. [The filter bank](sections.vive) updates those delays and processes each band, including an odd final sample. [Frame handling](frame.vive) owns input and output frames and propagates requests, errors and EOF to the linked filters.

The adapter loans FFmpeg's audio planes to checked workers. Per-band gain uses libavutil's selected floating DSP callback, so `-cpuflags` applies to both FFmpeg's and Vive's float DSP providers.

From the repository root, build the candidate and compare it with a configured stock FFmpeg 8.1.1 executable.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.crossover.build vive \
  --archive /path/to/ffmpeg-8.1.1.tar.gz --out /tmp/vive-crossover
PYTHONPATH=ports/ffmpeg python3 -m avfilter.crossover.check \
  /path/to/stock/ffmpeg /tmp/vive-crossover/vive/ffmpeg --native
```

The command compares every band’s PCM and frame records, including one-sample frames, maximal fanout, dB gains, nonfinite controls, and rejected options. Its linked graph client holds input frames, varies the order in which it drains output pads, checks observable option strings and verifies cancellation under all four floating-point rounding modes.
