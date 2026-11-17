# Enhancement-stream bitstream filters

This package replaces three registered FFmpeg filter implementations at
`239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Configure with
`--enable-libvive-enhancement-streams` and enable the individual BSFs.
The shared coded-bitstream reader and writer, Dolby Vision RPU codec, packet
and buffer ownership, and FFmpeg's option and filter registrations remain in C.

| Registered filter | Checked behavior |
| --- | --- |
| `dovi_rpu` | Choose the Dolby Vision configuration, select the final HEVC RPU or enhancement NAL, find the first Dolby T.35 AV1 metadata OBU, strip or regenerate it, and select compression and context recovery. |
| `lcevc_metadata` | Derive VUI presence flags and field values from the options, insert a VUI at a global configuration block, and request filler removal. The top-field chroma location follows the option and the bottom field retains FFmpeg's default. |
| `media100_to_mjpegb` | Find the field boundary, write both MJPEGB field headers, extract the low byte of each quantizer word, and copy each scan. Short word reads produce zero as in FFmpeg's bounded bytestream reader. |

## Public API comparison

`check.py STOCK_BUILD CHECKED_BUILD PROVIDER_DIR OUT` links the same C client
against both configurations, checks the checked caller objects for their five
Vive imports, and compares the packet trace and complete byte streams.
The client initializes the named filters through `av_bsf_list_parse_str`,
sends packets with observed buffer releases, drains, flushes and closes them.

On Darwin arm64 with Apple Clang 21, the stock build, checked build and
comparison each exited 0. The comparison matched 47,625 bytes of payload,
extradata and packet side data. It also matched timestamps, flags, positions,
stream indexes, error codes, configuration metadata and all 131 input-buffer
releases.

| Filter | Inputs | Output packets | Rejected packets | Cases |
| --- | ---: | ---: | ---: | --- |
| `dovi_rpu` | 32 | 30 | 2 | HEVC and AV1 key/non-key RPUs, strip, all three compression modes, synthesized/retained configuration, extradata at initialization and in packets, non-Dolby metadata, invalid RPUs and recovery. Two additional initializations rejected unsupported compression settings. |
| `lcevc_metadata` | 50 | 40 | 10 | Each VUI option, zero versus absent, combined options, filler with and without global configuration, packet-side extradata, and a reserved process-block size code. |
| `media100_to_mjpegb` | 49 | 49 | 0 | Truncated quantizer tables, absent and unaligned second fields, zero-length input, dimension narrowing, side data and output codec identity. |

An earlier stock run exited 139 in `ff_dovi_rpu_generate` when a non-key packet
repeated an RPU with default color metadata and no extension blocks. The
first key packet succeeded. The compression cases above use level-1 display
metadata. Both builds use FFmpeg's shared RPU generator.
