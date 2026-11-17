# Fixed-point audio DSP

The seven portable callbacks in FFmpeg's `AVFixedDSPContext` use four checked
[Surface workers](vectors.vive). The product worker supports elementwise Q31
multiplication, addition and reverse traversal. The window worker performs the
MDCT overlap-add, including the rounded, saturated 16-bit output. The other
workers implement the scalar product and butterfly sum/difference.

The original allocator installs the table and applies FFmpeg's x86 or RISC-V
CPU overrides. The [adapter](fixed_dsp_adapter.h) projects native arrays into
checked byte spans. If an input overlaps the destination, Surface reads the
shared samples from the destination itself. This preserves the order of
previous stores in reversed and mirrored traversals without copying an input.

Configure the pinned FFmpeg source with `--enable-libvive-fixed-dsp` and the
headers/archive from [the package](../../upstream/packages/fixed_dsp.py).
With a configured stock tree containing `libavutil/libavutil.a`, check either
delivery form from the repository root.

```sh
python3 ports/ffmpeg/avutil/fixed_dsp/check.py --source "$ffmpeg" --build "$stock_build"
python3 ports/ffmpeg/avutil/fixed_dsp/check.py --source "$ffmpeg" --build "$stock_build" --local-exports
```

Each delivery matched 1,077 calls through the original allocator's function
table on Apple M5 Max and Intel Xeon Platinum 8573C. The Xeon compiled the
M5 Surface exports against an assembly-enabled stock build. The comparisons
cover CPU dispatch, signed arithmetic, saturation, both window widths and
overlapping buffers. On M5, a co-compiled FFmpeg binary also decoded the FATE
7.1 DTS-HD MA sample to the same 19,202,048 PCM bytes as stock with default
and bitexact flags.

An FFmpeg build configured with `--enable-libvive-fixed-dsp` matched the
pinned C implementation when encoding and decoding stereo AC-3 Fixed at
96 and 448 kb/s. The fixed decoder also matched all 1,609,728 PCM bytes
from the stereo FATE sample and 2,064,384 bytes from the 5.1 sample.
Both inputs end in a partial frame, which both decoders reported.

The upstream MIPS attribution and both license notices are preserved in
[NOTICE](NOTICE).
