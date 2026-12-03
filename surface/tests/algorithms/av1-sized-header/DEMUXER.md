# The direct Surface header inside FFmpeg's OBU demuxer

The registered FFmpeg raw OBU demuxer invoked the direct Surface header 3,800
times. It accepted 3,784 headers and returned 16 ordinary format refusals, with
zero traps or output-publication violations. Under the same packet caller, the
existing Core provider produced the same leaf counts. Stock, Core and Surface
emitted **the same complete packet records in all 72 histories**.

Each arm returned 1,256 packet observations and 13,175,796 record bytes in
total. These counts repeat films under different I/O conditions. The original
[receiver](../../libraries/borrowed-bytes/av1/packet/original.c) writes the
payload and nine signed 64-bit metadata fields for each packet, including size,
flags, timestamps, duration and stream position. The comparison checked record
order and every byte, in addition to status and the original
[aggregate expectations](../../libraries/borrowed-bytes/av1/packet/expected.json).

## What ran

- **Media.** The repository's pinned [FFmpeg media recipe](../../../../benchmarks/studies/ffmpeg/reservation_products/formats/av1/media.py)
  reconstructed the six original OBU films from five FATE IVF streams and the
  tracked R210 seed. Full, 16-byte-prefix and one-byte-short forms produced 18
  media files. Each ran with 7-byte and 32,768-byte reads, seekable and
  nonseekable. All original lengths and each prior complete stock record
  identity matched.
- **Stock.** FFmpeg n8.1.1 Git revision
  `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` ran first on Darwin arm64.
  Its complete per-history outputs matched the stock record identities in the
  [historical packet run](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/packet-runtime.json).
- **Checked implementations.** The published [AV1 patch](https://github.com/vive-code-lang/vive/blob/dccf0f988c6506cddcba6ded5815e048455f1fed/ports/ffmpeg/av1_obu/ffmpeg.patch)
  and both checked arms used one separately built FFmpeg. Its Core arm linked the
  existing sized-header leaf. The Surface arm replaced that leaf with the result
  of the normal `./surface/vive emit-core-export` and Core `nativeC export`.
  The unchanged instrumented bridge counted actual leaf calls. The same 72 raw
  records in each checked arm were compared directly with freshly generated
  stock. Other checked AV1 functions retained their ordinary Core implementations.

Vive checkout `dccf0f988` contains the Source implementation from `741a4a892`.
Apple Clang 21 built the three native clients on the M5 Max. This study covers
the registered Git-distribution demuxer and its original caller. It did not
rerun the separately released source distribution or measure application speed.

The [replay packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/av1-demux-darwin-20261113.tar.gz)
retains build and link commands, per-history observations, historical and fresh
record identities, media retrieval identities, the exact Source, generated C,
consumer sources and redistribution notices. Input films and captured payload
bytes stay in scratch. Restore and review saved results with

```sh
python3 scripts/artifacts.py restore av1-demux-darwin --from release
root=.research-cache/evidence/pattern-in-scope/av1-demux-darwin-20261113
python3 -O "$root/review_saved.py" "$root"
```

Passing a raw-run directory as an additional argument also checks each recorded
file byte for byte against local stock and decodes every packet boundary.
