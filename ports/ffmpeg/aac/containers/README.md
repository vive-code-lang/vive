# AAC elementary-stream containers

ADTS puts a compact header on every AAC access unit. LOAS puts a sync header
around a LATM AudioMuxElement, which can reuse a previously transmitted
StreamMuxConfig. FFmpeg exposes them as two input formats and two output
formats.

| FFmpeg format | Surface implementation |
| --- | --- |
| `aac` input | Probes ADTS, resynchronizes, reads packets and handles tags between frames. [ADTS demuxer](demux/README.md) |
| `loas` input | Probes LOAS, opens the audio stream and feeds the shared raw reader and LATM parser. [LOAS demuxer](demux/loas.vive) |
| `adts` output | Writes ADTS headers, channel configuration, program-config elements and file tags. [ADTS muxer](adts_mux/README.md) |
| `latm` output | Writes LOAS frames and LATM stream configuration, including configuration changes and reuse. [LATM muxer](latm_mux/README.md) |

The complete build enables `--enable-libvive-aac-containers`,
`--enable-libvive-aac-adts-mux`, `--enable-libvive-latm-mux` and
`--enable-libvive-raw-demux` alongside the AAC codec and parser providers.

```sh
python3 ports/ffmpeg/aac/containers/check.py "$STOCK_BUILD" "$CHECKED_BUILD" "$FATE_SAMPLES"
```

The joint check takes five original AAC recordings through MP4, ADTS and
LOAS/LATM, compares packet times and wire bytes, decodes each result to PCM
and stream-copies it a second time. The recordings include a program-config
element, 5.1 SBR and parametric stereo. The individual checks exercise header
limits, refused writes and allocations, ID3 changes and parser state across
fragmented input.
