# Ogg codec mappings

`--enable-libvive-ogg-codecs` selects eight libavformat mappings. The registered callbacks use Surface to read identification and setup packets, interpret packet windows and convert codec granule positions into timestamps. The OGM mapping includes audio, video, text and the older DirectShow headers. Dirac includes both its current and legacy mappings. Vorbis handles setup modes, changed headers in chained streams, initial and final packet durations, and extradata. FFmpeg supplies the stream and packet structures, allocation, metadata APIs, and the Dirac sequence-header decoder.

The module uses the existing Ogg lace-span implementation. Generic Vorbis comment and chapter parsing uses the separately registered comment reader. Ogg Opus and FLAC have their own packages. The CELT mapping preserves FFmpeg 8.1.1's codec parameters, including the absence of a frame-size assignment.

The packet calculations originate in the retained [Ogg providers](https://github.com/vive-code-lang/vive/tree/a8a2e0dd3acf/ports/ffmpeg/ogg). Their LGPL notices are in `NOTICE`. The codec selection, packet decisions, and the native state updates in each adapter are visible in the corresponding `.vive` and `_host.h` files.
