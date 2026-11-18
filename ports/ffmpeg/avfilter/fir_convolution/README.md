# Partitioned FIR convolution

The `afir` filter convolves its first input with one or more impulse responses.
The impulse can have one channel shared by every signal channel, or a
separate response for each channel. It accepts planar binary32 and binary64
audio. For example, this graph applies a 31-tap fractional delay to a mono
stream.

```sh
ffmpeg -f f32le -ar 48000 -ac 1 -i input.f32 \
  -filter_complex 'afdelaysrc=d=2.5:t=31:r=48000[ir];[0:a][ir]afir=minp=16:maxp=64:irnorm=-1[out]' \
  -map '[out]' -c:a pcm_f32le -f f32le output.f32
```

[configuration.vive](configuration.vive) negotiates channel layouts and
precision and sets up the crossfade ramps. [schedule.vive](schedule.vive)
waits for the end of each required impulse stream, requests samples in blocks,
and owns the input and output frames during each filter job.

[segments.vive](segments.vive) partitions an impulse into increasingly large
blocks up to the configured maximum. [coefficients.vive](coefficients.vive)
normalizes the taps and prepares each frequency-domain partition. During
playback [kernels.vive](kernels.vive) advances each channel’s input history,
accumulates the transformed partitions, and mixes their overlapping outputs.
A change of impulse warms the new history before crossfading. The filter
uses FFmpeg’s AVTX interface for transforms and its filter graph for frame
allocation and thread jobs.

At startup, an impulse index beyond the number of connected inputs selects
the last input, just as a runtime switch does. An empty impulse at EOF reports
an invalid argument. A read error on either the signal or an empty impulse
reaches the downstream consumer. Short final frames advance the convolution
history by a full quantum while reading and emitting only their valid samples.

```sh
export PYTHONPATH=ports/ffmpeg
for mode in stock vive; do
  python3 -m avfilter.fir_convolution.build "$mode" --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
done
python3 -m avfilter.fir_convolution.check "$BUILD/stock/ffmpeg" "$BUILD/vive/ffmpeg"
```

The comparison checks raw samples and FFmpeg frame checksums against stock,
then checks finite samples against a separate time-domain convolution. Its
filter API client switches impulses during playback and observes the frames
on either side of the transition. A silent or DC-cancelling impulse can
produce a NaN when normalized. The comparison checks every resulting sample
for NaN and reports differences in its sign or payload. FFmpeg’s own native
builds can select different NaN encodings for the same inputs.
