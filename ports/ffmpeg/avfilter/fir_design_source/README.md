# FFmpeg frequency-response FIR source

The registered `afirsrc` accepts the FFmpeg 8.1.1 frequency, magnitude, phase,
window, tap count, frame size and sample rate options. [design.vive](design.vive)
parses each list through FFmpeg's numeric reader, checks the frequency points,
selects the FFT size and interpolates the complex response. It mirrors and
normalizes the inverse transform and applies the selected window. FFmpeg owns
the option table, allocator and inverse FFT. A grouped native expression computes the real and imaginary components together,
so the compiler can select the platform's paired sine and cosine routine.

[The FIR source modules](../fir_sources/) provide the 21 windows, format
negotiation, frame allocation and transfer, timestamp progression and EOF.
`afireqsrc` shares an upstream translation unit with `afirsrc` and keeps
its own registration.

The upstream count check accepts an extra magnitude or phase when the other
list matches the frequency count. It can also admit too few initialized
values. The latter case has no reproducible PCM oracle.

Run from the repository root with the FFmpeg 8.1.1 source archive.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.fir_design_source.build stock --out /tmp/afirsrc --archive ffmpeg.tar.gz
python3 -m avfilter.fir_design_source.build vive --out /tmp/afirsrc --archive ffmpeg.tar.gz
python3 -m avfilter.fir_design_source.check /tmp/afirsrc/stock/ffmpeg /tmp/afirsrc/vive/ffmpeg
nm -u /tmp/afirsrc/vive/libavfilter/asrc_afirsrc.o | grep vive_
```

The registered comparison covers exact PCM, frame sizes and timestamps, the
odd-tap warning, option aliases and refusals, repeated frequency points,
numeric suffixes and all window types.
