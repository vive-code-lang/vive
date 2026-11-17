# RK Audio

The decoder updates an arithmetic range coder as it reads each symbol.
Small alphabets use cumulative weights in a Fenwick tree. Each filter chooses
a signed error model from the size of its previous error, then predicts the
next sample from its history. The frame controller handles mono, stereo and
correlated stereo output in planar 8- or 16-bit PCM.
[Range decoder](decoder/range.vive) · [Adaptive alphabets](decoder/adaptive.vive) ·
[Predictor](decoder/filter.vive) · [Frame controller](decoder/frame.vive)

The model alphabets have fixed maximum sizes in the format. Their probability
tables live in the decoder's private workspace, so resetting a channel reuses
its storage. At the FFmpeg boundary, AVCodec owns the output frames and the
demuxer uses AVIO and the shared APE tag reader.
[FFmpeg decoder adapter](decoder/registered.h) · [Packet index and seek](format/format.vive)

Build FFmpeg with `--enable-libvive-rka-decode` and `--enable-libvive-rka-format`.
The registered FATE target is `fate-lossless-rka`. The comparison below also
exercises the probability updates against the upstream decoder, independent
channel and quality settings, short packets, flushes, probes and indexed seeks.

```sh
python3 ports/ffmpeg/rka/decoder/check.py \
  --stock /tmp/stock --checked /tmp/checked --samples /path/to/fate/samples \
  --out /tmp/rka-check
```

RK Audio decoding and demuxing are derived from FFmpeg's 2023 implementation
by Paul B Mahol, distributed under LGPL-2.1-or-later. [License](../upstream/licenses/COPYING.LGPLv2.1)
