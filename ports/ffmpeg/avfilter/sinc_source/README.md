# Kaiser-windowed sinc source

FFmpeg's registered `sinc` source generates a mono float impulse response.
[design.vive](design.vive) chooses the Kaiser beta and tap count, builds the
windowed low-pass prototypes, and combines or inverts them for high-pass,
band-pass and band-reject responses. It carries the first prototype's beta
into the second, preserves FFmpeg's odd-tap rounding and pads the result to
the next power of two. For subnormal cutoffs, the standard library supplies
the target's float-to-int conversion used by the Kaiser table lookup.

[phase.vive](phase.vive) converts a linear impulse to the requested phase.
It unwraps the spectrum, applies the log-magnitude cepstral window, mixes
the phase, finds the impulse peak and selects the forward or reversed output
interval. Checked math expressions call libm in the original precision. The
paired sine and cosine expression lets the target compiler use its joint
trigonometric routine. FFmpeg supplies the four in-place AVTX calls, the
public `av_bessel_i0` entry and buffer allocation. The [shared FIR source](../fir_sources/)
negotiates the sample format, delivers partial frames and signals EOF.
The original AVOptions, pad and filter descriptor remain registered.

From the repository root, use the pinned FFmpeg 8.1.1 archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.sinc_source.build stock --out /tmp/sinc --archive ffmpeg.tar.gz
python3 -m avfilter.sinc_source.build vive --out /tmp/sinc --archive ffmpeg.tar.gz
python3 -m avfilter.sinc_source.check /tmp/sinc/stock/ffmpeg /tmp/sinc/vive/ffmpeg --sweep --report /tmp/sinc/check.json
python3 -m avfilter.sinc_source.check_calls /tmp/sinc/vive /tmp/sinc/trace
```

The comparison checks all public options and aliases, bootstrapped beta,
Nyquist rejection, signed zero, subnormal cutoffs, the maximum tap count,
phase diagnostics, raw F32LE bytes and FRAMECRC through EOF. The variation
sweep compares 109 additional registered graphs. The diagnostic link counts
each checked export as it runs and compares its PCM with the uninstrumented
binary. Both Apple M5 Max arm64 and Rosetta x86-64 matched the stock output
with the native Bessel entry and with the checked libavutil Bessel provider.
[Qualification receipt](qualification.json)
