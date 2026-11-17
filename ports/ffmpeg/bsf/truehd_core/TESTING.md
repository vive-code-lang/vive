# Registered TrueHD core regression

The public probe uses FFmpeg 8.1.1's Atmos sample. Place it at
`$SAMPLES/truehd/atmos.thd`. Configure both builds with the `truehd` demuxer
and muxer, `mlp` parser, `truehd_core` BSF, and the `file`, `pipe` and `md5`
protocols. Enable `--enable-libvive-truehd-core` in the Vive build.

```sh
make -C "$STOCK" fate-truehd-core-bsf SAMPLES="$SAMPLES"
make -C "$VIVE" fate-truehd-core-bsf SAMPLES="$SAMPLES"
python3 ports/ffmpeg/bsf/truehd_core/check.py \
    --stock-build "$STOCK" --vive-build "$VIVE" \
    --sample "$SAMPLES/truehd/atmos.thd" --out "$PROBE"
```

The probe checks the official FATE digest of the concatenated packet payloads
and compares full traces from the registered BSFs. Each input uses an interior
data pointer, timestamps, flags, side data and reference-counted properties.
The shared cases retain a sibling packet across receive and verify its original
bytes. Cases cover major-header extensions, optional substream words, bad
lengths and checksums, flush, EOF, packet lifetime and writable-copy refusal.

A separate process checks the CRC table before and after public MLP parser
initialization. A valid Atmos header needs the initialized table. A fixture
with the cold table's checksum exercises the reverse transition. Surface computes
the MLP checksum with polynomial `0x002d`. The adapter exposes the initialization
state because FFmpeg can store a byte lookup table or CLMUL parameters in the same
opaque CRC allocation.

[Upstream Atmos sample](https://fate-suite.ffmpeg.org/truehd/atmos.thd)
