# H.264, HEVC and VVC metadata filters

FFmpeg 8.1.1 registers these filters as `h264_metadata`, `hevc_metadata` and `vvc_metadata`. The `--enable-libvive-h26x-metadata` build uses checked Surface callbacks to edit the coded-bitstream fragments for codec extradata, packet side data and access units. The stock AVOptions and CBS reader and writer supply the same public option names, syntax validation, serialization and packet ownership. The C adapters read and write the typed CBS fields, insert or delete units and SEI messages, and call FFmpeg's level-descriptor and display-matrix APIs. [FFmpeg registrations](ffmpeg.patch)

H.264 derives the delimiter's primary picture type from all slices, edits VUI, cropping and level fields, parses the user-data UUID, removes filler, and extracts or inserts display-orientation SEI using packet matrices and seek-point options. HEVC edits its VPS and SPS timing and level, infers unspecified VUI colour fields, and resolves crop offsets against the requested picture dimensions. HEVC and VVC share the delimiter scan. VVC uses the access unit's standalone or embedded picture header for the IRAP/GDR flag. [H.264](h264.vive) · [Display orientation](orientation.vive) · [HEVC](hevc.vive) · [VUI and cropping](sps.vive) · [Delimiters](delimiter.vive)

The public API comparison on macOS arm64 captured every packet and side-data byte, output extradata, timestamps, flags, status codes and buffer releases. Each initialized filter drained to EOF, flushed, and received the first input packet again. Stock and checked FFmpeg produced identical transcripts for all 67 cases.

| Filter | Cases | Input packets before replay | Output packets including replay | Receive errors excluding EAGAIN and EOF | Option or initialization refusals |
| --- | ---: | ---: | ---: | ---: | ---: |
| H.264 | 33 | 1,365 | 1,283 | 112 | 3 |
| HEVC | 24 | 1,397 | 1,175 | 245 | 1 |
| VVC | 10 | 188 | 183 | 14 | 1 |

The cases include malformed packets, allocation refusal and recovery, odd crop offsets, incompatible fixed-frame timing, colour and level options, display matrices, in-band parameter sets and a VVC packet missing its picture header. The checked registration objects import four Surface entry points. [Public API client](client.c) · [Comparison cases](check.py)

## Replay

Build static `libavcodec` and `libavutil` from the pinned FFmpeg source with `--enable-bsf=h264_metadata,hevc_metadata,vvc_metadata --enable-parser=h264,hevc,vvc`. In the checked build, apply `ffmpeg.patch`, add the headers and archive produced by `build.library` to the include and library paths, and enable `--enable-libvive-h26x-metadata`. The integrated media build discovers the same package. [Package](../../upstream/packages/bsf_h26x_metadata.py) · [Checked library](build.py)

Use FFmpeg's FATE samples in `$samples` and the two configured build directories in `$stock` and `$checked`. The H.264 baseline, High Profile and field-coded inputs are in this repository. The command writes both binary traces and a JSON summary to `$out`.

```sh
python3 ports/ffmpeg/bsf/h26x_metadata/check.py \
  --stock "$stock" --checked "$checked" --link "$link" --out "$out" \
  --hevc "$samples/hevc-conformance/AMP_A_Samsung_4.bit" \
  --hevc-hrd "$samples/hevc-conformance/HRD_A_Fujitsu_2.bit" \
  --hevc-tiles "$samples/hevc-conformance/TILES_B_Cisco_1.bit" \
  --vvc "$samples/vvc-conformance/AUD_A_3.bit" \
  --vvc-ph "$samples/vvc-conformance/PHSH_B_1.bit"
```

The Surface policy and adapters derive from FFmpeg 8.1.1's three metadata bitstream filters under LGPL-2.1-or-later. [Upstream notices](../../upstream/licenses/)
