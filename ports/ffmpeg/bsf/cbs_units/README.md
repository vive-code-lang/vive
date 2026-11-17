# Coded bitstream filters

The `cbs-units` package replaces the initialization and packet callbacks of three FFmpeg 8.1.1 registrations. FFmpeg still provides its codec-specific coded bitstream (CBS) parsers and writers, packet and side-data storage, option registration, and final cleanup. These filters use the public BSF framework's flush behavior.

| Registration | Surface implementation |
| --- | --- |
| `filter_units` | Parses pass/remove lists, selects passthrough or CBS processing, applies the configured discard operation, removes units in reverse order, and consumes empty packets with `EAGAIN`. The option scanner uses the host's `strtol` to retain FFmpeg's base and sign rules. |
| `trace_headers` | Enables the CBS trace callback, selects packet metadata to report, and reads extradata, packet side data and payload in FFmpeg's order. Each successful or failed read resets the fragment. |
| `h264_redundant_pps` | Coordinates the input and output CBS contexts. It makes each PPS writable, normalizes its initial QP, enables weighted prediction, and adjusts slice QP using the input parser's original PPS. It applies the same update to initial extradata, packet side data and payload. |

## Public API comparison

Build the pinned stock and patched FFmpeg trees with `--enable-bsf=filter_units,trace_headers,h264_redundant_pps`. In a minimal configuration, add `--enable-parser=av1,vvc` to both builds to exercise those CBS codecs. Enable `--enable-libvive-cbs-units` on the patched build with the package archive and headers on its library and include paths. From the repository root, run

```sh
python3 ports/ffmpeg/bsf/cbs_units/check.py \
    --stock /path/to/stock-build --vive /path/to/patched-build --work /tmp/cbs-units-check
```

The client compares packet and side-data bytes, output extradata, timestamps, flags, stream index, packet position, opaque references, buffer releases, formatted log records, and return codes through drain and flush. Cases cover H.264 Annex B and invalid length-prefixed input, AV1 temporal delimiter and padding OBUs, and VVC AUD and EOS NAL units. A second pass through `trace_headers` reads the rewritten H.264 stream. The fixture's weighted-prediction flag changes from 0 to 1, its initial QP offset from −3 to 0, and the tested slice deltas from 5 to 2.
