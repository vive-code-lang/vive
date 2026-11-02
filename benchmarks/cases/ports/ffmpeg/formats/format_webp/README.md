# WebP RIFF chunk traversal

The corpus uses the VP8X, ICCP, JUNK, empty unknown, EXIF and XMP chunk payloads from the extended-metadata WebP client. It preserves odd-byte zero padding and checks every returned offset. The original host-range study also used complete encoded VP8L containers. This case isolates the RIFF header call at three result layouts. [Metadata fixture](../../../../../../ports/ffmpeg/webp/check.py) · [Historical measurements](../../../../../../core/bench/optimizer/result-ranges/README.md)
