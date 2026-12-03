# RIFF audio format descriptions

`--enable-libvive-waveformat` selects the three shared WAVEFORMAT entry points in FFmpeg. WAV, Sony Wave64, AVI, ASF, Matroska A_MS/ACM and Microsoft sample descriptions in MOV use these functions.

The [reader](read.vive) handles the original 14-byte WAVEFORMAT record, PCMWAVEFORMAT, WAVEFORMATEX, extensible GUIDs, RIFX, HE-AAC and XMA. It consumes fields through AVIO and installs each accepted value in the caller’s codec parameters, including partial results on errors. The RIFF tag lookup refines integer and floating PCM through the [shared PCM codec mapper](../pcm/format_id).

The [writer](write.vive) chooses compact or extensible form, sets frame size and block alignment, and emits each codec's extra configuration. It preserves scalar and bulk AVIO calls so partial writes and direct-mode outputs keep their original behavior. A WAVE speaker mask represents a native channel layout. FFmpeg 8.1.1 under experimental strictness can read a pointer from the custom-layout union and write its low bits. The checked writer emits a zero mask for custom orderings. The dedicated writer comparison uses a corrected native reference for those masks.

Use the [paired build directories and scratch path](../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.
Set `SAMPLES` to the [FATE sample directory](../upstream/fate/README.md#add-the-official-samples).

```sh
python3 ports/ffmpeg/waveformat/descriptor_check.py "$STOCK" "$CHECKED" --out "$WORK/waveformat-descriptors"
python3 ports/ffmpeg/waveformat/write_check.py "$STOCK" "$CHECKED" --out "$WORK/waveformat-writer"
python3 ports/ffmpeg/waveformat/media.py "$STOCK" "$CHECKED" --samples "$SAMPLES" --out "$WORK/waveformat-media"
```

The first runner compares all 16-bit codec tags at six depths and exercises partial reads, failed allocations, AVIO errors and copied extradata after the input closes. The media runner checks original files and pipes plus native output from 20 encoding and container combinations. Its optional `--xbox` argument accepts an additional original Xbox XMA2 WAVE recording.
