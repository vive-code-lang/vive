# FIR coefficient sources

`afdelaysrc` produces a finite fractional-delay response. [delay.vive](delay.vive)
chooses the tap count, evaluates each shifted sinc coefficient and repeats the
first plane on every requested channel. The source uses FFmpeg's binary32
sines and cosines and its mixed-precision denominator. FFmpeg owns the frame
buffers and supplies the selected channel layout.

Finite coefficient sources instantiate [stream.vive](stream.vive). The
checked code negotiates the format, issues frames on demand, clips the last
frame, carries its starting tap as PTS and publishes EOF on the next request.
It transfers successful frames downstream and releases a frame if generation
fails. Sources with a precomputed table can use the checked byte-copy worker
and the `VIVE_FIR_TABLE_SOURCE` adapter in [vive_fir_adapter.h](vive_fir_adapter.h).

From the repository root, with the pinned FFmpeg 8.1.1 archive:

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.fir_sources.build stock --out /tmp/fir --archive ffmpeg.tar.gz
python3 -m avfilter.fir_sources.build vive --out /tmp/fir --archive ffmpeg.tar.gz
python3 -m avfilter.fir_sources.check /tmp/fir/stock/ffmpeg /tmp/fir/vive/ffmpeg
cc ports/ffmpeg/avfilter/fir_sources/frame_faults.c /tmp/fir/link/libvive_fir_sources.a -o /tmp/fir/frame_faults
/tmp/fir/frame_faults
```

The checks compare the complete binary32 PCM and each FRAMECRC record for
integer, fractional, zero and near-zero delays, automatic and explicit tap
counts, odd final frames and layouts spanning one to ten channels.
