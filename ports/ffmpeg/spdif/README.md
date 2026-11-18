# IEC 61937 transport

Surface constructs the S/PDIF burst header, chooses the carrier period, swaps byte order and unpacks bursts into packets. E-AC-3 can accumulate several frames per burst. DTS-HD tracks fallback and padding across packets. TrueHD interleaves payloads, marker words and silence in two alternating MAT buffers. FFmpeg owns the buffers, I/O and codec registration.

```sh
python3 ports/ffmpeg/spdif/check.py "$OUT/stock" "$OUT/vive" --samples "$SAMPLES"
```

The check compares the DTS state and diagnostic history directly. It then encapsulates eleven AC-3, E-AC-3, MPEG audio, AAC, DTS and TrueHD samples using both carrier byte orders, including four carrier rates for DTS. The little-endian carriers also go through format probing and extraction. Some carriers use types the stock demuxer cannot read. The summary counts successful probes and nonempty extractions separately.
