# VVC video parameter sets

[vps.vive](vps.vive) reads and writes the VPS, including layer ordering,
output layer sets, profile selection, decoded-picture buffer parameters and
per-set timing schedules. It delegates the nested profile, timing and trailing
bits to their codec services.

[layers.vive](layers.vive) counts output sets containing multiple layers.
A set qualifies if it contains two output layers, or if its sole output depends
on another layer. Recording the layers with direct dependencies during parsing
is sufficient for that decision. The checker compares it against explicit
transitive closure for every six-layer dependency graph and output mask.

A VPS keeps its first HRD schedule inline. Additional schedules decoded from
a stream share one typed, reference-counted allocation. The native fallback
had stored every schedule in the same slot. On a 208-bit VPS with rates 1 and
2 it rewrote the first rate as 2. Surface and [the corrected native
reader](native-ols-timing.patch) reproduce all 208 bits. Writers can repeat
their inline schedule or supply distinct additional records.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_cbs_vps.build /tmp/vvc-vps/link
python3 ports/ffmpeg/h26x/vvc_cbs_vps/check.py "$STOCK_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

Enable the VVC decoder, parser, metadata and trace filters, and raw VVC format
in both builds. The Surface build adds `--enable-libvive-vvc-cbs-vps`. The
tests compare legal, reserved and truncated layer sets with FFmpeg and check the
additional schedule's lifetime across ownership changes and allocation refusal.
