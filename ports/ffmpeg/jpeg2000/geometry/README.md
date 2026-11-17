# Shared JPEG 2000 component geometry

The checked implementation targets the built-in JPEG 2000 encoder and decoder in FFmpeg 8.1.1. It constructs tile-component resolutions, subbands, precincts, codeblocks and tag trees. It derives quantization steps and Tier-1 contexts, propagates significance, and traverses partially allocated components for cleanup. The adapter owns FFmpeg structure layout, pointer binding, allocation, diagnostic output, thread-once initialization and calls into the DWT and image-size APIs.

The opt-in descriptor is in `package.py`. Apply `ffmpeg.patch` to the pinned FFmpeg source, build the archive with `build.py OUTPUT --core CORE --native CORE/.lake/build/bin/nativeC --no-local-exports`, and configure FFmpeg with `--enable-libvive-j2k-geometry`, `--extra-cflags=-IOUTPUT` and `--extra-ldflags=-LOUTPUT`.

## Component checkpoint

On Apple M5, the patched `jpeg2000.o` imported all eleven exported roots. The independent stock and checked binaries built with `check.c` produced identical 2,143,600-byte traces. They exercised the context lookups at all 65,536 flag values, 64 coding styles across 100 termination passes, signed ceiling divisions, significance-neighbor updates, and 36 encoder/decoder component layouts spanning three transforms and three quantization styles. Each component run initialized four resolution levels, recorded geometry, quantization, layer allocation and tag-tree parents, reset the component, and freed it.

The probe uses an explicit encoder/decoder predicate to select component allocation behavior and links FFmpeg's stock DWT object and libavutil. Registered packet decoding, encoding, allocator failures and Xeon execution remain unverified for this package. Keep the descriptor opt-in until the registered checks run.
