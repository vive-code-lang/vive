# CRI ADX and AHX demuxer

`--enable-libvive-adx-demux` installs three checked callbacks in FFmpeg 8.1.1's `ff_adx_demuxer`. They recognize the CRI signature, read the declared header into FFmpeg-owned extradata, select ADX or AHX and set the sample rate and time base. ADX packets contain up to 128 groups of 18 bytes per channel. The reader trims a partial final group when at least one complete group is available. AHX uses the registered raw partial-packet reader. [Surface implementation](demux.vive) · [FFmpeg bindings](adx_demux.h)

The comparison builds the registered format object against the stock FFmpeg libraries. It compares probe scores, AVIO reads and seeks, packet bytes and flags, timestamps, stream fields, extradata, errors and allocation failures. Both the in-memory AVIO driver and ffprobe use the real demuxer registration. `--checked-base` can overlay the three callbacks on a build that already has checked MPEG audio providers. `--media-ffmpeg` supplies a fixture encoder when that build omits the ADX encoder. [Comparison driver](check.py)

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root.

```sh
python3 ports/ffmpeg/avformat/adx/check.py --stock "$STOCK" --work "$WORK"
```

On 2026-11-17 the default and AHX-enabled GPL comparisons each exited 0 on Apple M5 Max and F89 x86-64. Each profile matched 1,344 probe scores, 69 AVIO traces and 63 ffprobe results across 21 fixtures. A 79-byte stereo ADX read produced 72 bytes, two groups and a cleared corrupt flag. A 35-byte read returned `AVERROR_INVALIDDATA` with the 35-byte packet still attached. The default profile matched 100,224 ADX PCM bytes per host. With the optional AHX decoder, parser and bitstream filter enabled, eight file and pipe decodes matched 737,280 PCM bytes across four container sample rates. [Qualification summary](qualification.json)
