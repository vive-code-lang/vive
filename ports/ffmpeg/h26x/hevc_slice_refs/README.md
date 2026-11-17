# HEVC slice reference syntax

The registered software decoder reads prediction weights and long-term references through [syntax.vive](syntax.vive). Both reference lists use the same weight reader. It handles monochrome slices, signed weight deltas, chroma offset clipping and partial updates on refusal. The long-term reference reader combines SPS entries and slice entries, advances their POC cycles independently, and rejects reconstructed POCs outside the decoder’s signed 32-bit range.

Both procedures use the [shared H.26x Golomb reader](../golomb.vive). The [adapter](hevc_slice_refs_adapter.h) binds fields in FFmpeg’s private slice and reference structures, forwards diagnostics and restores the caller’s bit position.

```sh
python3 ports/ffmpeg/h26x/hevc_slice_refs/check.py --stock /path/to/stock-build \
  --out /tmp/hevc-slice-refs /path/to/fate-suite/hevc-conformance/LTRPSPS_A_Qualcomm_1.bit
```

Use a pinned FFmpeg 8.1.1 stock build with HEVC demuxing and decoding, rawvideo encoding and the framemd5 muxer. The check compares the original helpers’ status, bit cursor, diagnostics and all partially written arrays. On Apple arm64, 1,522 cases matched, including 966 refused inputs. Five conformance streams produced 1,061 matching frame records in the real decoder. All 162 configured HEVC conformance references passed with both checked helpers enabled.
