# A two-stream MOV through both Vive commands

The fixture contains 13 RGB24 QuickTime Animation frames at 11 fps and 10,400 stereo PCM16 samples per channel at 8,800 Hz. Stock and hybrid FFmpeg wrote the same 46,889-byte MOV. Both readers recovered the original 15,873 RGB bytes and 41,600 audio bytes from both writers. The stream includes delta and duplicate frames. [Packet timestamps and output sizes](macos.json)

The hybrid decoded video into 13 Paeth-filtered PNGs. The standalone `vive-ffmpeg` decoded each PNG from stdin, reproducing 21,164 independently expected RGBA bytes. On the audio route, hybrid FFmpeg wrote PCM to a pipe connected to standalone Vive’s FLAC encoder. Both FFmpeg readers decoded its 29,804-byte output to the original PCM. The three FLAC packets spanned 4,096, 4,096 and 2,208 samples. The checked `vive-ffprobe` agreed with stock on all 26 MOV records, three selected audio records, and the complete FLAC timeline.

The command suite at `98590c7` repeated those checks and added a second physical pipe carrying FFmpeg’s unknown-length WAVE. Vive’s streamed WAVE and raw PCM inputs produced byte-identical FLAC, including the seekable output metadata. The packet probe was reused from the `a1b0682` archive, and the media libraries remained at `e0ef85c`. [WAVE pipe replay](wav-pipe-macos.json)

The integrated stock/hybrid FFmpeg libraries came from the twelve-library build at `e0ef85c`. A separate clean Git archive at `a1b0682` supplied the rebuilt Core compiler, both standalone commands and the test driver. FFmpeg owns MOV I/O and the QTRLE and PNG encoders. Vive owns the selected QTRLE decode, standalone PNG parsing and pixels, FLAC encode, and the probe’s packet loop. The probe uses libavformat for stream discovery and packet reads. No timing was taken in this run.

With the same rebuilt compiler, the packet probe passed 13 comparisons, eleven failures and eight compiler/trust-boundary rejections under ASan/UBSan. The PNG runner at `2836bc7` exercised 38 golden images, 42 malformed files, four file-policy refusals, six unsupported formats and 39 generated FATE images. Thirteen FATE images matched the standalone profile. The Core compiler and standalone production sources were identical between the two revisions. [Packet sanitizer run](packet-macos-sanitized.json) · [PNG sanitizer run](png-macos-sanitized.json)

After building the paired FFmpeg executables, build the standalone media command and packet probe against the same configured hybrid as the command below. `SUITE` is the paired build directory, and `PROGRAMS` is the output directory for both Vive commands. [Paired FFmpeg build](../../upstream/media.md)

```sh
(cd core && lake build nativeC)
python3 ports/ffmpeg/build.py --out "$PROGRAMS"
python3 ports/ffmpeg/packet_probe/build.py --ffmpeg-build "$SUITE/vive" --output "$PROGRAMS/vive-ffprobe"
python3 ports/ffmpeg/commands_check.py \
  --stock-build "$SUITE/stock" --hybrid-build "$SUITE/vive" \
  --cli "$PROGRAMS/vive-ffmpeg" --probe "$PROGRAMS/vive-ffprobe" \
  --media-revision "$MEDIA_REVISION" --program-revision "$PROGRAM_REVISION" --report commands.json
```
