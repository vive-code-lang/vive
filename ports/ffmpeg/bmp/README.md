# BMP parser, decoder and encoder

Vive recognizes BMP frame boundaries, reads Windows and OS/2 headers, expands palettes and RLE runs, and writes the bitmap header, palette and rows. FFmpeg supplies the public parser and codec contexts and owns the packet and frame buffers.

Build the FFmpeg and FFprobe programs from the pinned FFmpeg codeload archive. Run from the Vive repository root and use absolute paths for the compiler, archive and output directory.

```sh
python3 ports/ffmpeg/bmp/build.py vive --archive "$ARCHIVE" --out "$BUILD" \
  --native "$NATIVEC" --cc clang --local-exports -j 4
```

The build enables all three roles through `--enable-libvive-bmp`. The default provider links a separate archive. `--local-exports` exposes the same checked functions to Clang inside the three registered callers. The upstream media builder discovers all three callers through the BMP package registration.

The [public encoder qualification](../../../benchmarks/results/2026-11-06-bmp-encoder/README.md) records palette refusal behavior, all twelve registered pixel formats and full-encode timings on both FFmpeg distributions.
