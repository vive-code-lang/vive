# Checked media inside FFmpeg

`media_build.py` builds stock and Vive-backed `ffmpeg` and `ffprobe` from the same upstream revision, compiler and feature configuration. The hybrid enables nine external libraries for G.711, QOI, IMA WAV, YUV4MPEG2, FLAC, fixed-point volume, packed PCM24, H.264/HEVC NAL extraction and the 8-bit H.264 4×4 inverse transform. The checked modules execute inside FFmpeg’s registered callbacks. Codecs, formats, filter behavior and hardware paths outside the port remain in upstream FFmpeg.

From the repository root, build the Core compiler and fetch the pinned FFmpeg archive with `reference.py`. Then run the paired build and file comparisons. `--profile checked` selects the dependencies used by the acceptance suite. `--profile builtin` keeps FFmpeg’s default built-in software components, with external library autodetection off. Each profile has its own ignored output directory. Pass `--out` to choose a different one and `--mode stock` or `--mode vive` to build one side separately.

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/reference.py
python3 ports/ffmpeg/upstream/media_build.py --profile checked
python3 ports/ffmpeg/upstream/media_check.py
python3 ports/ffmpeg/upstream/media_build.py --profile builtin
python3 ports/ffmpeg/upstream/media_check.py \
  --stock-build .research-cache/ffmpeg/vive-media-builtin/stock \
  --vive-build .research-cache/ffmpeg/vive-media-builtin/vive
```

The build applies each component’s original patch to the pinned FFmpeg sources. The feature registrations in `configure` share nearby lines, so the builder uses Git to merge their independent changes against the common upstream file. It checks the actual imported symbols of ten codec, format and filter objects and compares the registered components reported by the two executables. `--report PATH` writes a machine-readable build or acceptance receipt. All original license terms and upstream notices apply. [Upstream notices](licenses/) · [Vive license](../../../LICENSE)

## Whole-file comparisons

| Pipeline | What is compared |
|---|---|
| FLAC → fixed-point volume → A-law and μ-law WAVE | Both WAVE files, independently modeled audio, packet timing, and CRC-damaged input |
| Packed S24BE in MOV → S32LE | Packed bytes, signed PCM samples and MOV packet timing |
| H.264 → YUV4MPEG2 → QOI | Three known YUV frames, their timestamps and first-frame RGBA pixels after the upstream color conversion |
| IMA WAV → fixed-point volume → FLAC | Both FLAC files, decoded PCM and timing |

Both writers’ six files matched byte-for-byte, and both readers decoded both versions to the expected audio or pixels. The H.264 path exercises Vive NAL extraction while upstream FFmpeg reconstructs slices and converts YUV to RGB. MOV multiplexing and WAVE muxing within the FFmpeg executable also remain upstream. The standalone checked WAVE muxer has its own file suite.
