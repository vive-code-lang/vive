# HEVC video parameter sets

The HEVC decoder and parser use the same video parameter set (VPS) reader. Surface handles profile compatibility, sublayer levels, coded-picture-buffer descriptions, VPS admission and replacement. The adapter connects those operations to FFmpeg's shared bit reader, reference-counted parameter sets, diagnostics and multilayer extension decoder. [VPS reader](vps.vive) · [Profile and timing syntax](parameters.vive) · [FFmpeg registration](ffmpeg.patch)

From the repository root, build FFmpeg 8.1.1 with and without this provider using the same configuration. Set `ARCHIVE` to the pinned FFmpeg source archive and `OUT` to a build directory.

```sh
python3 ports/ffmpeg/h26x/hevc_vps/build.py stock --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/hevc_vps/build.py vive --archive "$ARCHIVE" --out "$OUT"
python3 ports/ffmpeg/h26x/hevc_vps/check.py "$OUT/stock" "$OUT/vive"
```

The probe compares return values, bit positions, all retained parameter fields and ordered diagnostics. It exercises truncated profile bodies, inherited timing flags, CPB limits, allocator failures, repeated VPS data and replacement with dependent sequence and picture parameter sets. The reader writes several fields before it can discover a malformed value, so the probe compares the resulting state after failures too. [Probe](check_params.c) · [Inputs](check.py)

Pass elementary HEVC streams to compare decoded frame hashes and replay the VPS NAL units through the reader. With a FATE sample directory, the probe also replays the VPS payloads in every available HEVC conformance stream. It runs six upstream frame-reference tests covering HRD, VPS IDs and 10-bit 4:2:2 range-extension profiles.

```sh
python3 ports/ffmpeg/h26x/hevc_vps/check.py "$OUT/stock" "$OUT/vive" \
    clip.hevc multiview.bit --fate-samples "$FATE_SAMPLES"
```
