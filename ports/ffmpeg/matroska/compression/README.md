# Matroska content encodings

The registered demuxer's `mkv-compression` provider handles track encoding
scope, codec-private replacement, encryption key IDs and packet decompression.
An encoding can apply to codec-private bytes, packets, or both. Track setup
keeps the existing buffer reference for unchanged data and transfers decoded
allocations to FFmpeg. [Track setup](track.vive)

Header stripping copies the saved prefix. For LZO, zlib and bzip2, Surface
controls buffer growth, decompressor completion, failed allocations, final
padding and output publication. FFmpeg supplies allocators and the selected
decompressor ABI. The LZO call can use the shared AVUtil Surface provider.
[Decompression](decode.vive) · [LZO](../../avutil/lzo/)

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/matroska/compression/check.py --stock "$STOCK" --checked "$CHECKED" \
    --work "$WORK/content" --report "$WORK/content.json"
```

Enable zlib and bzip2 in both profiles for the complete comparison. Original
Matroska FATE media exercise zlib and bzip2 ProRes, LZO audio, FLAC channel
mappings and missing WavPack codec-private data.
