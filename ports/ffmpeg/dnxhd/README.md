# VC-3 header recognition

The FFmpeg 8.1.1 adapter uses the same native Vive header rules in the raw DNxHD format probe, codec parser, decoder and MOV writer. It recognizes classic DNxHD prefixes and the aligned DNxHR data offset. The raw probe checks the dimensions and compression ID in a borrowed byte slice. The registered parser carries its rolling prefix, dimensions and remaining frame size across fragments in Vive. FFmpeg combines the returned boundaries into packets. The encoder uses the same native profile sizes and writes each coding-unit header into its borrowed output buffer.

Run `python3 build.py PREFIX --cc clang`, apply `ffmpeg.patch` to FFmpeg, and configure with `--enable-libvive-dnxhd --extra-cflags=-IPREFIX --extra-ldflags=-LPREFIX` using the absolute prefix. The default compiles checked roots with their C callers. Use `--no-local-exports` to select the external archive.
