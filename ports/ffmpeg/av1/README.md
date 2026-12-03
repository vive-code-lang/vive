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

## Compare with stock

From the repository root, set `OUT` to the paired build root and `SAMPLES` to the FATE sample tree. The probe links clients against the libraries in the stock and Vive build directories. It compares parser transitions, frame and tile state, metadata, flush histories and remuxed IVF bytes. Add `--vectors "$SAMPLES/av1-test-vectors"` for the eleven conformance vectors. [Paired build](../upstream/media.md#build-and-compare) · [Probe](check.py)

```sh
work=$(mktemp -d)
python3 ports/ffmpeg/av1/check.py --stock "$OUT/stock" --vive "$OUT/vive" \
  --work "$work" --samples "$SAMPLES/av1"
```

For pixel comparisons, configure both builds with the hardware backend and pass it to the same command, for example `--hwaccel videotoolbox` on a supported Mac. The runner compares the return status and raw video bytes from each build. It reports the number of decoded streams and lists any matching accelerator refusals separately.

The comparisons require the AV1 parser, decoder, source demuxers, MP4 and IVF muxers. The checked providers are `--enable-libvive-av1-picture`, `--enable-libvive-av1-decoder`, `--enable-libvive-cbs-av1`, `--enable-libvive-av1-syntax`, `--enable-libvive-av1-obu` and `--enable-libvive-av1-demux`. The probe reads the candidate configuration before selecting the decoder, coded-bitstream, OBU and demux checks.
