# JPEG 2000 Tier-1 and MQ

The FFmpeg 8.1.1 patch adds `--enable-libvive-j2k-tier1`. It replaces the
classical codeblock pass scheduler, significance propagation, refinement,
cleanup, ROI reconstruction and all three dequantization loops in
`jpeg2000dec.c`. It also replaces the arithmetic coding, raw decoding,
renormalization, marker stuffing and flush operations in `mqc*.c`.
The pass decoder imports the shared context arithmetic from
[`../geometry/context.vive`](../geometry/context.vive).

The C adapters transport pinned FFmpeg state and its probability tables and
deliver diagnostics. MQ initialization still assigns FFmpeg's fixed interval,
code, raw-mode fields and the start pointer in C. The package declaration in
`package.py` is opt-in while combined registered media qualification is pending.

On Apple M5, separate stock and patched executables used FFmpeg's original
private codeblock and dequantization entry points and public MQ functions. They
produced identical bytes for 5,120 encoder decisions with flushes, 20,520
decoder decisions, 160 codeblocks and 96 dequantization cases. The comparison
included the diagnostic stream, register states, flag arrays, reconstructed
samples, return values, emitted bytes and destination padding.
[Focused comparison](m5-focused.json).

Rebuild with `python3 ports/ffmpeg/jpeg2000/tier1/build.py OUT --core core
--native core/.lake/build/bin/nativeC --no-local-exports`, apply
`ffmpeg.patch` to the release, and configure with `--enable-libvive-j2k-tier1
--extra-cflags=-IOUT --extra-ldflags=-LOUT` (use absolute paths for OUT). The
next check runs official JPEG 2000 FATE targets and compares media and encoded
packets on M5 and physical Xeon with the family packages enabled.
