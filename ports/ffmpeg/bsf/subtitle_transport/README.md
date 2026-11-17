# Subtitle transport bitstream filters

The matched FFmpeg 8.1.1 build selects these three registered filters with
`--enable-libvive-subtitle-transport`. Each keeps its original FFmpeg name,
codec IDs and options.

| Registered filter | Surface behavior |
| --- | --- |
| `eia608_to_smpte436m` | Select the CDP frame rate and sample coding, advance the 16-bit sequence, normalize caption triples, and write the aligned ANC record and CDP checksum. |
| `smpte436m_to_eia608` | Validate and iterate ANC records, select the first supported CDP, skip optional time code, and return the precise caption byte span or parse outcome. |
| `pgs_frame_merge` | Validate PGS segments, retain presentation and keyframe state, split at display-set boundaries, and decide when to copy properties, retain a tail, signal corruption or drain. |

The adapters bind the AVOptions, log FFmpeg diagnostics and manage real
`AVPacket` storage, properties and reference transfers. The caption decoder
releases the consumed packet when the ANC iterator rejects a malformed entry.
FFmpeg 8.1.1 returns from that branch before freeing its packet. The caller
receives the same error in both builds.

From the repository root, use the registered media builder followed by the
packet probe. Supply the pinned FFmpeg 8.1.1 archive and a scratch directory.

```sh
python3 ports/ffmpeg/upstream/media_build.py --archive "$FFMPEG_ARCHIVE" --out "$BUILD"
python3 ports/ffmpeg/bsf/subtitle_transport/check.py \
    --stock-build "$BUILD/stock" --vive-build "$BUILD/vive" --out "$BUILD/subtitle-transport-test"
```

The probe also accepts minimal static builds containing the three BSFs.
It checks the undefined Vive symbols in each registered caller and compares
complete public send/receive traces with stock. Cases cover all eight frame
rates, the six supported sample codings, wrapping types, sequence rollover,
partial triples, truncation, time codes, mixed ANC entries, malformed lengths,
PGS passthrough and merge, the two-filter caption chain, allocation failures,
held output, flush and EOF. Per-input destructors track the original payload
and property lifetimes. The two trace files retain output bytes, timestamps,
side data, flags, ownership and diagnostics.

The caption wire translation derives from FFmpeg's 8.1.1 `eia608_to_smpte436m.c`,
`smpte436m_to_eia608.c` and `smpte_436m.c` by Jacob Lifshay. The PGS merger
derives from `pgs_frame_merge.c` by John Stebbins. These translations retain
the upstream LGPL-2.1-or-later license.
