# AV1 parser and decoder

The registered FFmpeg AV1 parser and decoder consume the same coded-bitstream structures as upstream. The parser publishes frame dimensions, sample aspect ratio, color, profile and timing. The decoder owns packet and OBU order, reference frames, tile ranges, global motion, skip mode, film grain, display metadata and the accelerator callback sequence.

| Surface source | Responsibility |
| --- | --- |
| [parser.vive](parser.vive), [picture.vive](picture.vive) | Temporal units, extradata, frame geometry, pixel format and frame rate |
| [receive.vive](receive.vive), [lifetime.vive](lifetime.vive) | Packet receive, partial frame progress, reference refresh, output, flush, open and close |
| [context.vive](context.vive) | Sequence admission, device format negotiation, frame buffers and discard policy |
| [prediction.vive](prediction.vive), [motion.vive](motion.vive), [tiles.vive](tiles.vive) | Prediction state and tile byte ranges consumed by hardware |
| [output.vive](output.vive) | Frame side data, mastering display and light metadata, film grain, T.35 captions and HDR |
| [packet.vive](packet.vive), [demux](demux) | AV1 packet splitting and registered Annex B and low-overhead OBU inputs |
| [Raw grammar](syntax) | Sequence and frame headers, tile groups, film grain and metadata payloads |
| [cbs](cbs) | Coded-bitstream fields, OBU reading, writing, size backpatches and fragment assembly |
| [videotoolbox.vive](videotoolbox.vive), [levels.vive](levels.vive) | Apple sequence records and unit submission, and level selection for the native hardware encoders |
| [Container configuration](../av1_obu/format.vive) | AV1CodecConfigurationRecord, sequence metadata, borrowed and copied packet filters |

FFmpeg 8.1.1's native AV1 decoder delegates pixel reconstruction to a hardware accelerator. The host headers bind FFmpeg's typed records, references, buffers and callbacks. Optional software decoders such as libdav1d have separate registrations. The checked OBU grammar feeds the same typed records to the codec and to the read-only instance used by containers.

Compare two configured builds with the public parser and packet probes, per-frame reference/warp/tile state, display and flush histories, the original FATE files and VideoToolbox on supported Macs.

```sh
python3 ports/ffmpeg/av1/check.py --stock /tmp/stock --vive /tmp/vive \
  --work /tmp/av1-check --samples /path/to/fate/av1 \
  --vectors /path/to/fate/av1-test-vectors --hwaccel videotoolbox
```

The native reference and checked builds must enable the AV1 parser, decoder, source demuxers, MP4 and IVF muxers, and the selected hardware backend. Enable `--enable-libvive-av1-picture`, `--enable-libvive-av1-decoder`, `--enable-libvive-cbs-av1`, `--enable-libvive-av1-syntax`, `--enable-libvive-av1-obu` and `--enable-libvive-av1-demux` to exercise the native decoder, both bitstream readers and the container paths. Without an accelerator, omit `--hwaccel` to qualify the parser, frame state, lifecycle and remux behavior. The check reports a hardware format refusal separately from decoded pixels.
