# Registered PNG and APNG encoding

The `libvive_png_encoder` integration feeds the native PNG and APNG encoders' zlib stream from checked Vive rows. The encoder reads signed-stride frame planes, gathers each Adam7 pass, chooses filters and emits IDAT and sequenced fdAT chunks. For APNG, Vive computes the changed rectangle, performs inverse blending against a disposal candidate, and writes the frame control chunk. FFmpeg selects the smallest compressed candidate and manages delayed packets, frame references, ancillary metadata and zlib. [Encoder adapter](encode.inc) · [Inverse blending](inverse.vive) · [Chunk writer](packet.vive)

The public AVCodec comparison covers all ten PNG encoder input formats and all nine APNG formats, six prediction options, Adam7 and ordinary rows, negative strides, multiple compression levels, metadata, changed and repeated frames and a changed APNG palette. The direct observer compares packet bytes, flags, timing, extradata and drain results. [Comparison](check_encoder.py) · [Observer](observe_encode.c)

Configure the patched FFmpeg 8.1.1 source with `--enable-zlib --enable-libvive-png-encoder` and the provider's include and library paths. The FFmpeg native builder discovers the provider from its package definition. [Build](build.py) · [Patch](encoder.patch) · [Package](../upstream/packages/png_encoder.py)
