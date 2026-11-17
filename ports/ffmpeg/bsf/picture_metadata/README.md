# ProRes, Hap QA and DV packet filters

The registered `prores_metadata`, `hapqa_extract` and `dv_error_marker` bitstream filters use checked Vive procedures for packet ownership and payload changes. FFmpeg supplies the AVOptions, reference operations and logging. The combined media build enables the provider through its [package registration](../../upstream/packages/bsf_picture_metadata.py).

- ProRes validates the selected primaries and matrix coefficients at initialization. For every received packet it acquires writable storage, checks the frame signature and header size, then updates the requested color fields. [ProRes header](prores.vive)
- Hap QA validates short and extended section lengths, selects the requested texture from the first two sections, and forwards a slice of the original packet buffer. The pinned filter seeks to byte four and counts a four-byte texture header even when it read an extended length. [Hap QA sections](hapqa.vive)
- DV builds the 76-byte marker for both block layouts from the configured color. It scans complete 80-byte DIF blocks and acquires writable storage on the first matching video block. An unmatched packet keeps its original reference. [DV marker](dv.vive)

All three filters receive a packet reference into the public output shell. Checked control flow either publishes that reference or unreferences it on failure. The native adapters borrow packet bytes again after copy-on-write. [Packet ownership](packet.vive)

## Check against FFmpeg 8.1.1

With the Core native compiler built, run from the Vive repository root. Supply the codeload archive for FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`.

```sh
python3 ports/ffmpeg/bsf/picture_metadata/check.py \
  --archive /path/to/ffmpeg.tar.gz --work /tmp/vive-picture-metadata
```

The harness builds independent stock and Vive libavcodec archives. It drives both through public AVBSF lookup, init, send, receive, drain and flush. Each build must match the same expected output bytes, error status and reference behavior for 400 ProRes, 228 Hap QA and 144 DV packet observations. The packet cases cover a unique buffer, a shared buffer, a read-only buffer and a read-only buffer with allocation denied on receive. They check nonzero input offsets, timestamp and side-data preservation, initial and post-receive EAGAIN, EOF, flush and release counts.

Three changed Vive sources are linked to the same registered FFmpeg objects. They move a ProRes transfer write, change which Hap texture is selected, and invert DV status matching. The public client checks the resulting bytes or rejection for each change. [Public client](client.c) · [Cases and controls](check.py)

The translated behavior follows FFmpeg's LGPL-2.1-or-later implementations. ProRes and Hap QA credit Jokyo Images. DV error marking credits Michael Niedermayer. [Pinned upstream filters](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf) · [Upstream licenses](../../upstream/licenses/)
