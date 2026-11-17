# Packet noise and inspection

FFmpeg 8.1.1 registers the public `noise` and `showinfo` filters as usual.
With `--enable-libvive-bsf-tools`, the checked operations select the noise
amount and drops, advance packet and byte state and update packet contents.
FFmpeg parses and evaluates AVExpr expressions, owns packet storage and
formats log messages. The checked `showinfo` operation computes each packet's
Adler-32 from seed zero and advances the packet count.

## Public AVBSF differential

Build static stock and checked FFmpeg trees with `--enable-bsf=noise,showinfo`.
The checked tree also needs the package patch, configure flag, headers and
archive. Run from the repository root:

```sh
python3 ports/ffmpeg/bsf/packet_tools/check.py "$scratch" "$stock_build" \
    --checked "$checked_build" --archive "$link/libvive_bsf_tools.a"
```

The driver links `client.c` separately against each product and saves each
case's log and emitted bytes in the scratch directory. Omitting the two
checked-product arguments exercises the stock client against the independent
expectations alone.

The macOS arm64 differential passed 35 defined cases with 198 packets per
product. It compares complete callback messages, packet bytes, ownership
and copy-on-write, timestamps, side data, backpressure, flush, EOF and
allocation-failure recovery. Expression cases distinguish NaN, signed
zero, positive and negative fractional operands, legacy drop precedence and
timestamps that round to the AV_NOPTS sentinel in AVExpr's binary64 values.
An all-255 packet advances the 32-bit noise state to 0xffffff00, then three
bytes cross the wrap point. Every emitted `showinfo` checksum is independently
checked against zlib with initial value zero.

Five additional two-packet probes record behavior outside the domain defined
by the stock C arithmetic. With `drop=-0.5` or negative infinity, this stock
build dropped the first packet and forwarded the second. With
`amount=2147483648` or positive infinity, it logged INT_MAX and forwarded
both. The checked product returned AVERROR_INVALIDDATA on both packets for
all four expressions. For `drop=-2147483648` both products dropped then
forwarded. The script preserves these host observations separately because
stock converts out-of-range values to int, negates INT_MIN or takes a
remainder with a zero divisor.
