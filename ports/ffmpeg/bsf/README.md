# Checked FFmpeg packet filters

The checked providers cover FFmpeg 8.1.1’s 50 bitstream filter registrations. A filter receives an FFmpeg packet and may forward it, split it into shared slices, buffer it with other packets, or emit a new packet. Surface decides those transitions. The native adapters supply the packet and codec APIs each filter needs. The `null` registration forwards directly through the shared packet queue. [Queue implementation](packet_queue/queue.vive) · [Public queue tests](packet_queue/check.md)

## Trim a packet through the registered filter

From the Vive root, [prepare the pinned FFmpeg source and compiler](../upstream/README.md#prepare-the-source-and-compiler). With `ARCHIVE` set, build the focused pair. Send a single four-byte packet containing `ABC` followed by a zero byte.

```sh
base=$(mktemp -d)
python3 ports/ffmpeg/bsf/build.py --out "$base" --mode stock --archive "$ARCHIVE"
python3 ports/ffmpeg/bsf/build.py --out "$base" --mode vive --archive "$ARCHIVE"
for mode in stock vive; do
  printf 'ABC\0' | "$base/$mode/ffmpeg" -v error -f data -raw_packet_size 4 -i pipe:0 \
    -map 0:d -c copy -bsf:d chomp -f data "$base/$mode.bin"
done
cmp "$base/stock.bin" "$base/vive.bin"
od -An -tx1 "$base/vive.bin"
```

Expect `cmp` to exit 0 and `od` to print `41 42 43`, the bytes for `ABC`. The data demuxer sets the packet boundary. The `-c copy` path sends that packet through `chomp`, which shortens its visible length, and the muxer writes the remaining bytes. See the [ownership and refusal checks](acceptance/README.md) to test whether the callback preserves a reference to the original buffer.

## Choose a bitstream filter

The focused pair includes a subset of registrations. Run `"$base/vive/ffmpeg" -bsfs` to list them. For other registrations use the family-specific build in its guide or the [paired media build](../upstream/media.md#build-and-compare). To operate on decoded frames, use [libavfilter](../avfilter/README.md).

| Work on | Filters | Implementation guides |
|---|---|---|
| Packet inspection, timestamps and headers | `null`, `chomp`, `dump_extra`, `noise`, `showinfo`, `setts`, `extract_extradata`, `remove_extra`, `filter_units`, `trace_headers` | [Packet noise and inspection](packet_tools/README.md), [timestamps](setts/README.md), [extradata](extradata/README.md), [coded bitstream units](cbs_units/README.md) |
| Audio framing and metadata | `aac_adtstoasc`, `ahx_to_mp2`, `opus_metadata`, `dca_core`, `eac3_core`, `truehd_core`, `pcm_rechunk` | [ADTS](adts.md), [AHX and Opus](audio_framing/README.md), [DTS and E-AC-3](core_audio.md), [TrueHD](truehd_core/TESTING.md), [PCM](pcm_rechunk/README.md) |
| H.264, HEVC and VVC | `h264_mp4toannexb`, `hevc_mp4toannexb`, `vvc_mp4toannexb`, `h264_metadata`, `hevc_metadata`, `vvc_metadata`, `h264_redundant_pps`, `dts2pts` | [AVC](h264_annexb/README.md), [HEVC](hevc_annexb/README.md), [VVC](vvc_annexb/README.md), [metadata](h26x_metadata/README.md), [PPS](cbs_units/README.md), [picture ordering](timestamp_reorder/README.md) |
| AV1, VP9 and EVC frames | `av1_frame_merge`, `av1_frame_split`, `av1_metadata`, `evc_frame_merge`, `vp9_metadata`, `vp9_raw_reorder`, `vp9_superframe`, `vp9_superframe_split` | [Temporal framing](temporal_framing/README.md), [metadata](codec_metadata/README.md), [decode and display order](vp9_raw_reorder/README.md), [superframe framing](vp9_superframe/wire.vive) |
| Other video formats and enhancement data | `apv_metadata`, `mpeg2_metadata`, `mpeg4_unpack_bframes`, `prores_metadata`, `dv_error_marker`, `hapqa_extract`, `mjpeg2jpeg`, `mjpegadump`, `media100_to_mjpegb`, `dovi_rpu`, `lcevc_metadata`, `imxdump` | [APV and MPEG-2](codec_metadata/README.md), [MPEG-4](mpeg4_unpack/README.md), [ProRes, DV and Hap](picture_metadata/README.md), [JFIF](mjpeg2jpeg/README.md), [MJPEG-A](mjpegadump/README.md), [Media 100 and enhancement data](enhancement_streams/README.md), [IMX](imx.vive) |
| Captions and subtitles | `mov2textsub`, `text2movsub`, `eia608_to_smpte436m`, `smpte436m_to_eia608`, `pgs_frame_merge` | [MOV text](movsub.vive), [closed-caption transport and PGS](subtitle_transport/README.md) |

The pinned configuration puts AHX behind FFmpeg’s GPL option. Use `--gpl` with the [combined builder](../upstream/media_build.py) to include it in both the stock and checked products. The family guides describe their public AVBSF replay and any native services they use, including coded-bitstream parsing, AVExpr evaluation and diagnostic formatting.

## Chomp and dump-extra

Use `chomp` to remove trailing zero bytes from a packet. `dump_extra` prepends codec extradata to eligible packets, skipping duplicates. The default operates on keyframes, and `freq=all` operates on every packet. Both registered filters run checked Vive procedures for their byte policy and for the lifetime of each packet. The Matroska reader imports the same prefix policy. [Byte operations](packet.vive) · [Packet custody](custody.vive) · [FFmpeg registrations](ffmpeg.patch)

`BsfInput` holds the received reference. Chomp publishes that buffer with its shorter length. Dump-extra either moves the original reference to the caller or allocates a destination. The destination’s type changes from `BsfOutput<BsfDataOnly>` to `BsfOutput<BsfPropsCopied>` only after FFmpeg successfully copies timestamps, side data and opaque references. Filling the packet consumes the destination on success. A failure returns it to the checked caller for release along with the input. Both destination phases use the same disposal procedure. FFmpeg supplies the actual packet operations and lends bounded spans to the existing checked byte procedures. The native callback keeps its addresses private and permits one receive per invocation. [Native adapter](packet_io.h)

The recorded public AVBSF test compared 612 packet shapes in each of three modes across pristine, production, diagnostic and sanitized builds. It checks EAGAIN, flush, EOF, nonzero data offsets, empty payloads, timestamps, duration, positions, side data and retained buffer identity. The registered command also matches stock output for files and pipes. The input MP4 contains distinct key and non-key packets. [Original byte-policy receipt](results.json) · [Fixture](check.py)

Nine custody cases check exact FFmpeg status, output bytes, and reference counts. One sets the allocator limit to a single byte and refuses the destination. Another allows a small destination while denying the 4 KiB side-data copy. An external payload reference and an opaque reference survive each failure and their release callbacks each run once. Compiler rejection cases include use after forwarding, publication before copying properties, and losing the destination on a refused property copy. A source-only change forced a normal 17-byte prefixed packet to reuse the original 12-byte buffer through the same registered FFmpeg objects. [Custody replay](custody_check.py) · [Captured status, calls and object imports](custody-results.json)

### Exercise the packet lifecycle

The public API check uses the pair from the first example and relinks instrumented callback objects. The C compiler in the pair needs its AddressSanitizer and UndefinedBehaviorSanitizer runtimes. Set `REFERENCE_FFMPEG` to an FFmpeg 8.1.1 executable with MPEG-4 and MPEG-2 video encoders and MP4/MOV muxers to generate the fixtures. The [`builtin` profile](../upstream/media.md#build-and-compare) provides one at `$OUT/stock/ffmpeg`.

```sh
python3 ports/ffmpeg/bsf/check.py --stock-build "$base/stock" --vive-build "$base/vive" \
  --reference "$REFERENCE_FFMPEG" --report "$base/packet-results.json"
```

On agreement, the JSON includes the matching API outputs, refusal results and output lengths for the file and pipe commands. The [historical custody replay](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/ports/ffmpeg/bsf/README.md#chomp-and-dump-extra) used compiler and runtime `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7`. Its source-mutation probe expects the older branch syntax. [Linux x86-64 replay](results/linux-x86_64/README.md)

The Vive implementations follow FFmpeg 8.1.1’s LGPL-2.1-or-later bitstream filters. The original chomp author is Alex Converse and dump_extradata is by Michael Niedermayer. The patch retains upstream notices. [FFmpeg chomp](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf/chomp.c) · [FFmpeg dump_extradata](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf/dump_extradata.c) · [Upstream licenses](../upstream/licenses/)
