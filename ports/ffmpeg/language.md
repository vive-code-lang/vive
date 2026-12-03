# What the media port changed in Vive

A PNG filter operates on one row of a larger buffer. A FLAC decoder needs
to report how far it advanced in two buffers. An MPEG-4 encoder may ask its
caller to retry a frame. The port uses a different part of Core to express
each of these contracts. Start with the smallest example that resembles
your operation, then follow its call into FFmpeg.

## Compiling packed media

**Lend the active byte range.** The PNG rasterizer calls
`png_unfilter_inplace filtered[pos,n] row[0,n] .. count ?`. The first window
starts at the current input position and spans `n` bytes. The second covers
the first `n` bytes of the reusable output row. Core checks both ranges
before the call. Inside the filter, byte zero is the start of the window.
The caller recovers its full views on return. Writes completed before a
subsequent refusal can still be visible. This lets the filter process
Adam7 passes of different row widths without copying each residual into a
full-width row. [Rasterizer](png_file_raster.vive) · [Call-scoped windows](../../core/bench/byte-windows/README.md) · [Window, offset and copy comparison](results/png/windows/README.md)

**Give each count a name and a unit.** The FLAC `frame` procedure returns
`pcmBytes` for the decoded output and `consumedBytes` for the compressed
input. The first determines how many output bytes the caller can publish.
The second locates the next compressed frame. The native export receives
two result pointers and publishes the counts on success. For reading the
compressed fields, the shared bit reader supports bounded unary codes,
so the decoder can derive a limit from the valid residual range.
[Frame implementation](flac.vive) · [Native result ABI](../../core/bench/host-results/README.md) · [Bit reader](../../core/std/bit_reader.vive) · [Decoder checks](flac_decode.md)

**Encode ownership in the operation's result.** In the MPEG-4 encoder, a
send that would block returns a `RetryFrame` containing the original frame
and its encoder. Receiving a packet allows the caller to write that packet
and resubmit the same frame. After a successful flush, the encoder can
only drain packets. A mux write consumes its packet even if the write
fails. The simpler packet probe alternates between `EmptyPacket` and
`Packet`, reusing the shell once its payload is released.
[Encoder loop](encode/driver.vive) · [Ownership tests](encode/custody_check.py) · [Probe loop](packet_probe/probe.vive) · [Host bindings](packet_probe/demux.vive)

## Source and maintenance cost

For a source-size comparison, count the code needed for the same public
operation, including its bindings. The [PCM pilot](authoring/README.md)
retains the first independent C and Core submissions, the held-out checks
and a later revision using packed layouts. The [buffered recoder study](results/recode/authoring/README.md)
counts the driver, stage protocol and bindings separately. Its compiler
study follows a private helper name shared by the encoder and decoder
modules through the [resolver regression](../../core/bench/foreign/private_names.py).
The [counting script](source_cost.py) measures authored text with
`o200k_base` and `cl100k_base`. Total agent cost also depends on prompts,
tool calls and repairs.

## Differences that still matter

To reproduce a timing, identify what the driver times. The
[G.711 comparison](results/README.md) times the same `AVCodec` API in two
builds. The [complete recoder comparison](results/recode/bench-runs/a096baa/README.md)
includes command startup, decoding, encoding, muxing and I/O. Match the
input, host, compiler and build configuration before comparing either
ratio to a fresh run.

Early `map` experiments used a separate C loop emitted by the compiler.
Core `fc13a806` removed that path. For current compilation, consult the
[native runtime boundary](../../core/runtime/README.md). The
[original study at `6110b259`](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/language.md)
retains the source counts, timings, unsuccessful designs and links to
per-case results for their measured revisions. Use the
[porting guide](PORTING.md) for a fresh profile.
