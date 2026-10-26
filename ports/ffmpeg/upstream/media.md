# Checked media inside FFmpeg

`media_build.py` builds stock and Vive-backed `ffmpeg` and `ffprobe` from the same upstream revision, compiler and feature configuration. The hybrid enables eleven external libraries for G.711, QOI, IMA WAV, YUV4MPEG2, FLAC decoding and encoding, fixed-point volume, packed PCM24, H.264/HEVC NAL extraction, the 8-bit H.264 4×4 inverse transform, and PNG scanlines. Both builds enable zlib for PNG/APNG inflation. The checked modules execute inside FFmpeg’s registered callbacks. Codecs, formats, filter behavior and hardware paths outside the port remain in upstream FFmpeg.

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

The build applies each component’s original patch to the pinned FFmpeg sources. The feature registrations in `configure` share nearby lines, so the builder uses Git to merge their independent changes against the common upstream file. It checks the actual imported symbols of twelve codec, format and filter objects and compares the registered components reported by the two executables. `--report PATH` writes a machine-readable build or acceptance receipt. All original license terms and upstream notices apply. [Upstream notices](licenses/) · [Vive license](../../../LICENSE)

## Nine-library release at `c44f848`

| Pipeline | What is compared |
|---|---|
| FLAC → fixed-point volume → A-law and μ-law WAVE | Both WAVE files, independently modeled audio, packet timing, and CRC-damaged input |
| Packed S24BE in MOV → S32LE | Packed bytes, signed PCM samples and MOV packet timing |
| H.264 → YUV4MPEG2 → QOI | Three known YUV frames, their timestamps and first-frame RGBA pixels after the upstream color conversion |
| H.264 with coded residuals → YUV4MPEG2 | Four I/P pictures, 6,144 decoded YUV bytes and packet timestamps from both writers and readers |
| IMA WAV → fixed-point volume → FLAC | Both FLAC files, decoded PCM and timing |
| MPEG-4 video and AAC audio in MP4 | Builtin profile only. Whole file, decoded audio/pixels, packet times and reordered video packets |

Both profiles matched on seven complete files, and both readers decoded both writers’ files to the expected audio or pixels. The 32×32 H.264 residual stream produced one I and three P pictures. A private relink of the hybrid executable recorded 50 full transforms with nonzero AC coefficients and six DC-only transforms on that same decode-to-Y4M command. YUV-to-RGB color conversion, WAVE muxing and MOV multiplexing in the hybrid remain upstream. [Checked profile](../results/combined/checked-macos-pipelines.json)

The builtin stock and hybrid executables both registered 480 decoders, 169 encoders, 359 demuxers, 181 muxers and 443 filters, with matching names. They produced an eighth byte-identical file, a 54,708-byte MP4 combining upstream MPEG-4 Part 2 video and AAC audio. Both readers agreed on all 60 packet timestamps, including five reordered video packets, and reproduced 55,296 YUV bytes and 192,512 PCM bytes. [Builtin profile](../results/combined/builtin-macos-pipelines.json)

These macOS arm64 binaries use Vive `c44f848` and the acceptance driver at `739af72`. Each hybrid imports 27 distinct Vive functions from ten FFmpeg objects. Neither stock executable imports one. The builtin `ffmpeg` grew from 21,753,064 to 21,837,352 bytes. The small-profile executable grew from 5,476,168 to 5,543,896 bytes. These are executable file sizes with this compiler and configuration. [Builtin build](../results/combined/builtin-macos-build.json) · [Checked build](../results/combined/checked-macos-build.json)
