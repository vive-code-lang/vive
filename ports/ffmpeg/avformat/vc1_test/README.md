# VC-1 test bitstreams

FFmpeg’s `vc1test` demuxer and muxer read and write SMPTE 421 Annex L files with the `.rcv` extension. The Surface reader checks the signature, reads the four-byte WMV3 configuration, handles fixed and variable clocks, and preserves packet flags, positions and timestamps. The writer records the length and key bit for each nonempty packet. It fills in the final frame count when the output is seekable. FFmpeg supplies AVIO, stream allocation and packet storage. [Reader](read.vive) · [Writer](write.vive)

A stream without WMV3 configuration returns `AVERROR_INVALIDDATA` from the checked writer. The original registered writer dereferenced a null configuration pointer in that case.

Run the callback and public media comparisons from the repository root. They cover short reads, seeking, allocation failures, truncated input, fixed and variable rates, and both official RCV samples over files and pipes.

From the Vive root, complete the [source and compiler setup](../../upstream/README.md#prepare-the-source-and-compiler) and keep `ARCHIVE` set to the pinned codeload archive. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
pair=$(mktemp -d)
P=ports/ffmpeg/avformat/vc1_test
python3 "$P/build.py" stock --archive "$ARCHIVE" --out "$pair"
python3 "$P/build.py" vive --archive "$ARCHIVE" --out "$pair"
python3 "$P/check.py" "$pair/stock" "$pair/vive" "$SAMPLES/vc1/SMM0005.rcv" "$SAMPLES/vc1/SMM0015.rcv"
make -C "$pair/vive" SAMPLES="$SAMPLES" fate-vc1test_smm0005 fate-vc1test_smm0015
```
