# RIFF WAV input

The WAV reader handles RIFF, big-endian RIFX, and the 64-bit RF64 and BW64
variants. On seekable inputs it can find the audio descriptor after the data
chunk, collect footer metadata, and return to the first audio byte.

| Source | What it reads |
| --- | --- |
| [fields.vive](fields.vive) | File signatures, aligned RIFF chunks, WAVEFORMAT and XMA2 descriptors |
| [header.vive](header.vive) | The RIFF header, ds64 sizes, duplicate chunks and data boundaries |
| [chunks.vive](chunks.vive) | SMV video, cue chapters and labels, RIFF INFO and embedded ID3 tags |
| [bext.vive](bext.vive) | Broadcast Wave fields, unsigned time references, basic and extended UMIDs, and coding history |
| [finish.vive](finish.vive) | Sample counts, final codec layout, stream metadata, and audio packet sizing |

WAV and Sony Wave64 use the same [input defaults](../input/settings.vive)
and [packet and seek callbacks](../packet/README.md). The C adapters connect
the reader to FFmpeg's AVIO, native stream structures, metadata dictionaries,
WAVEFORMAT parser, and ID3 services.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.
Set `SAMPLES` to the [FATE sample directory](../../upstream/fate/README.md#add-the-official-samples).

```sh
python3 ports/ffmpeg/wav/demux/check.py "$STOCK" "$CHECKED" --out "$WORK/vive-wav" --samples "$SAMPLES"
```

The checker calls the registered probe and header callbacks with seekable and
streaming AVIO, short reads, allocation faults and callbacks that change the
stream layout. It compares metadata and intermediate stream state. It also
opens original WAV, SMV, XMA2 and IEC 61937 recordings and compares their
packets and decoded audio or video.
