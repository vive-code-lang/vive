# Binaural headphone renderer

The first stream contains the programme audio. Each mapped channel also has
an impulse response for the listener's left and right ears. Responses can
arrive as independent stereo streams or as consecutive pairs in one packed
stream. The filter waits for the response streams to end, then renders the
programme to packed stereo binary32.

The Surface code follows FFmpeg’s LGPL implementation by Paul B Mahol (2017), Andreas Fuchs and Wolfgang Hrauda (2013–2015). Its four parts are listed below.

* `setup.vive` resolves the channel map, builds input pads and negotiates
  formats. `gain.vive` converts decibels to linear gain for both the main and LFE channels.
* `coefficients.vive` sizes the ring and transform buffers, consumes response
  frames and places each pair in its channel bank. The time-domain filter
  uses reversed taps. The frequency-domain filter transforms forward taps
  through FFmpeg's AVTX interface.
* `time.vive` takes dot products over a sliding history. `frequency.vive`
  transforms each input channel, multiplies its spectrum by its response,
  adds the channels, then saves the inverse transform's tail for the next
  frame. Both paths mix the LFE channel at its configured gain and count
  samples that exceed full scale. The time-domain reductions preserve the sum order of the selected CPU implementation.
* `frame.vive` drives the input queues, runs both ear jobs, forwards output
  timestamps and releases frames on allocation, processing and delivery
  errors.

The port reports an exhausted empty response as invalid data. The original
8.1.1 filter can keep requesting it indefinitely. Independent response
streams after the first may use wider storage, as in FFmpeg. A mono response
on one of those pads cannot supply the stereo pairs and is refused. Packed
channels beyond FFmpeg's channel-map storage are skipped.

Build and compare both implementations against the pinned FFmpeg source archive.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.headphone.build stock --archive "$archive" --out "$build"
PYTHONPATH=ports/ffmpeg python3 -m avfilter.headphone.build vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/avfilter/headphone/check.py "$build/stock/ffmpeg" "$build/vive/ffmpeg"
```

On x86-64, Clang can choose different NaN payloads for the FFT channel sum
when both channels supply quiet NaNs. Its vector and scalar loops from the
same FFmpeg source produce different bytes. The default comparison is exact.
A second stock executable isolates this case. It must match the Surface
output byte for byte. The checker also verifies that every changed word was
a quiet NaN in both outputs and that all frame timestamps and sizes match.

In a second stock build, recompile just the original headphone translation
unit with Clang's loop vectorizers disabled.

```sh
PYTHONPATH=ports/ffmpeg python3 -m avfilter.headphone.build stock --archive "$archive" --out "$control"
make -C "$control/stock" -f Makefile -f "$PWD/ports/ffmpeg/avfilter/headphone/scalar-reference.mk" ffmpeg
python3 ports/ffmpeg/avfilter/headphone/check.py "$build/stock/ffmpeg" "$build/vive/ffmpeg" --scalar-stock "$control/stock/ffmpeg"
```
