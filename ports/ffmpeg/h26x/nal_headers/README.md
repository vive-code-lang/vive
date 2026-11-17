# NAL unit headers

FFmpeg's H.264, HEVC, VVC and LCEVC readers share the Surface header decoder
in [header.vive](header.vive). It returns the consumed bit count and updated
record fields on success and failure. The FFmpeg adapter advances its native
bit reader and retains the original codec-specific log.

Use a configured, built FFmpeg 8.1.1 stock tree for the comparison. Both its
source directory and its static libraries are needed.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.nal_headers.build /tmp/nal-headers/link --core "$PWD/core" --no-local-exports
python3 ports/ffmpeg/h26x/nal_headers/check.py "$STOCK_BUILD" /tmp/nal-headers/link/libvive_nal_headers.a "$FATE_SAMPLES/hevc/hevc-monochrome.hevc" "$FATE_SAMPLES/vvc/Hierarchical.bit"
```

The probe compares all 65,536 prefixes with 8 and 16 logical input bits for each
reader. Seeding the reused record before each call exposes partial updates on
malformed input. The executable check then relinks the stock decoder with the
patched packet splitter and compares decoded frame records against its original
binary. It always includes an independently generated three-frame AVC stream.

The four decoder log name tables live in [names.vive](names.vive). The build reads
their checked byte images into static FFmpeg string arrays. The registered readers
use the usual FFmpeg logger and its original formatting. The direct probe compares
all 160 complete debug messages with the pinned decoder.
