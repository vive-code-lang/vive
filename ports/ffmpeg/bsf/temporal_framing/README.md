# AV1 temporal units and EVC access units

FFmpeg 8.1.1 registers the checked filters under their original names. The build option is `--enable-libvive-temporal-framing`. The patch keeps the upstream registrations, initialization and teardown. The filter callbacks call these Surface procedures.

- [AV1 merge](av1_merge.vive) requires a delimiter at the start of a temporal unit, rejects interior delimiters, appends OBUs, and drains the previous unit on a delimiter or EOF. CBS parses and writes the OBUs. The two fragments exchange roles when a unit is published.
- [AV1 split](av1_split.vive) counts frames, finds complete frames and tile groups, and emits references to the input buffer. It keeps leading and trailing OBUs, clears PTS on hidden frames, and forwards the unconsumed suffix if splitting fails. FFmpeg supplies the parsed frame fields and packet references.
- [EVC merge](evc_merge.vive) reads [length-prefixed NAL boundaries](evc_wire.vive), chooses the parameter-set or slice parser, and uses the profile and picture order count to decide when to emit. FFmpeg supplies the SPS, PPS, slice header and POC implementation, buffer allocation, and packet API.
- Both mergers select the first timestamped packet's properties or retain the first packet's position if no timestamp arrives. EVC releases a superseded reference before taking the new one. The pinned stock filter overwrites the reference, leaving one input buffer outstanding after close. The replacement probe compares packet bytes, timing, side data, opaque references and receive statuses, then reports the release counts separately. [Property selection](timing.vive) · [Public AVBSF check](check.py)

From the repository root, build Core's `nativeC` and use the codeload archive for FFmpeg commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Build products and packet traces go under the chosen output directory.

```sh
base=/tmp/vive-ffmpeg-temporal
port=ports/ffmpeg/bsf/temporal_framing
python3 "$port/build.py" --archive "$ffmpeg_archive" --out "$base"
python3 "$port/check.py" --stock "$base/stock" --checked "$base/checked" \
    --link "$base/link" --out "$base/tests"
```

The check uses the repository's three-frame R210 AV1 IVF file and generated EVC baseline and main profile NALs. It compares public packet bytes against expected frames and compares the stock and checked traces, including shared-buffer identity and release, interior offsets, packet properties, buffered receives, allocation refusal, flush and EOF. The EVC fixtures exercise framing and parsed slice headers. The check exercises the framing APIs. Codec decoding and performance remain unmeasured.

Add `--fate-samples "$FATE_SAMPLES"` to the check command to replay six full AV1 IVF files and the EVC Akiyo baseline stream. The AV1 filters split 204 temporal units into 250 frame packets and merged those packets back into the original bytes. EVC consumed 303 NAL packets and emitted 300 byte-matched access units. Both builds returned the same 822 receive statuses and released all 757 input buffers. The separate timestamp-replacement case released one of two input buffers on stock and both on the checked build.

The filter logic follows FFmpeg’s LGPL-2.1-or-later implementations credited to James Almer. FFmpeg's notices remain in its source. [Pinned upstream filters](https://github.com/FFmpeg/FFmpeg/tree/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/bsf) · [License texts](../../upstream/licenses/)
