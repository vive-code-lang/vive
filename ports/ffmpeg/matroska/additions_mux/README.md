# Matroska BlockAdditions muxing

FFmpeg 8.1.1 discards AV1 LCEVC enhancement data when copying packets into Matroska. The registered muxer writes the original enhancement bytes under BlockAddID 4 with the V-Nova ITU-T T.35 prefix `b4 00 50 00`. The matching demuxer exposes those bytes as `AV_PKT_DATA_LCEVC`. [Demux provider](../additional/)

The checked writer assembles BlockMore children and track mappings with the existing EBML encoder. It also handles opaque codec additions and HDR10+. When a single AV1 packet carries both LCEVC and HDR10+, it assigns HDR10+ ID 5 and maps both IDs to type 4. Matroska requires a different ID for each BlockMore in a packet. The native adapter obtains packet views, calls FFmpeg's HDR10+ serializer and sends borrowed spans to AVIO. [EBML encoder](../../mkv_mux/ebml.vive) · [RFC 9559 §5.1.3.5.2.3](https://www.rfc-editor.org/rfc/rfc9559.html#section-5.1.3.5.2.3)

Seekable output starts with the upstream single-mapping TrackEntry. At the trailer, each entry that used both IDs grows by 11 bytes. The muxer moves the buffered Info and Tracks masters toward the SeekHead, so cluster and cue positions stay valid. An unused attachment slot covers the growth for a single AV1 track, including the Tracks length field. The header reserves any additional capacity up front. Nonseekable AV1 tracks declare both mappings in the initial TrackEntry because later packets can carry either or both payloads. Ordinary AV1 packets keep their bytes and timestamps. WebM keeps its existing mappings.

Enable `--enable-libvive-mkv-additions-mux` when building the candidate. Enable `--enable-libvive-mkv-additional` for typed demuxing. The comparison uses the unmodified upstream binary as well as a second binary with typed demuxing and the original muxer.

Use `STOCK` and `CHECKED` from the [build guide](../../libraries.md#choose-the-build)
and `SAMPLES` from the [FATE setup](../../upstream/fate/README.md#add-the-official-samples). For `TYPED_DEMUX` use a third build with the input provider and upstream muxer. For an SDK comparison add `--sdk "$SEEDED_LCEVC_FFMPEG"`, pointing to an LCEVC-enabled FFmpeg executable.

```sh
python3 ports/ffmpeg/matroska/additions_mux/check.py \
  --ffmpeg "$CHECKED/ffmpeg" --probe "$CHECKED/ffprobe" \
  --stock "$STOCK/ffmpeg" --old-mux "$TYPED_DEMUX/ffmpeg" \
  --samples "$SAMPLES"
```

The public check reads the original AV1, VP9 HDR10+ and VP8 alpha FATE media. It inspects the EBML payloads and track mappings, compares packet hashes and timestamps across two remux generations, and exercises both T.35 providers on one packet. The optional SDK check compares all enhanced and base picture bytes with the original input.
