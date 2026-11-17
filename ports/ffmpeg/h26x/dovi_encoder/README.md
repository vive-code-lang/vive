# Dolby Vision RPU encoder

FFmpeg’s `dovi_rpu` bitstream filter uses this Surface implementation to rewrite Dolby Vision metadata in HEVC and AV1. The same provider implements `ff_dovi_configure` for encoders and `ff_dovi_configure_from_codedpar` for packet filters. Build pinned FFmpeg 8.1.1 with `--enable-libvive-dovi-encoder`. The [decoder](../dovi/README.md) and [bitstream filter](../../bsf/enhancement_streams/README.md) can be selected independently.

[Configuration](configure.vive) selects the profile, level and compatibility mode from the coded format and metadata. [RPU generation](generate.vive) manages retained mappings, display metadata and compression across successive frames. It orders the [reshaping curves](mapping.vive), [color metadata](color.vive) and [versioned extension blocks](extensions.vive) on the bitstream. [Wrapping](wrap.vive) writes the CRC and terminator, then returns raw RPU bytes, emits an escaped HEVC NAL or packs the payload into the AV1 T.35 envelope.

The adapter projects FFmpeg’s C structs, transfers side-data ownership and calls its bit and CRC primitives. On cold compressed input with default color metadata or no retained extensions, the encoder treats the cache as empty. This fixes the null-cache crash in the pinned C generator.

From the repository root, build stock and checked tools from the same source archive.

```sh
for variant in stock vive; do
    python3 ports/ffmpeg/h26x/dovi_encoder/build.py "$variant" \
        --out "$WORK" --archive "$FFMPEG_811_TAR"
done
python3 ports/ffmpeg/h26x/dovi_encoder/check.py "$WORK/stock" "$WORK/vive" "$FATE_SAMPLES"
python3 ports/ffmpeg/h26x/dovi_encoder/tests/generate.py "$WORK/stock" "$WORK/vive" --sanitizers
```

The public check rewrites the profile 5, 7, 8.1 and 8.4 MOV samples with each compression setting. It compares the filter’s status, diagnostics and elementary stream bytes. It decodes regenerated streams and compares picture checksums and public Dolby Vision metadata. The generator test covers errors after each allocation, output custody, cache reorder and three cold histories. The smaller tests in `tests/` exercise configuration, both extension versions and bit-exact coefficient encoding.
