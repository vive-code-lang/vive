# RIFF WAVE

Use this guide for the registered FFmpeg formats. For integer PCM in
`vive-ffmpeg` see the [standalone WAVE conversion](../wave/README.md#convert-packed-samples).

FFmpeg 8.1.1 can select the [RIFF, RIFX, RF64 and BW64 reader](demux/header.vive) with `--enable-libvive-wav-demux` and the [RIFF and RF64 writer](mux/mux.vive) with `--enable-libvive-wav-mux`. The public format descriptors, option layouts and BEXT metadata names come from [checked registration data](registration.vive).

The reader handles multiple data chunks, BEXT and ID3 metadata, cues and labels, the XMA2 header and SMV video. The writer emits BEXT fields and optional peak envelopes, then uses the final extent to update RIFF sizes or promote the reserved header to RF64. Nonseekable outputs keep the sizes the writer could know at header time.

Wave and [Wave64](../w64) share the [packet reader and seek callback](packet), [input parameter and DTS probe helpers](input) and [WAVEFORMAT descriptors](../waveformat). Wave stores [RIFF INFO metadata](../riff/info). Wave64 uses GUID chunks and eight-byte alignment.

Run against matching pristine and selected FFmpeg build directories. The media comparison needs the upstream FATE sample tree. The other runners exercise registered callbacks with custom AVIO, including sparse outputs past 4 GiB, metadata updates during callbacks, short reads and allocation failures.

Use the [paired build directories and scratch path](../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.
Set `SAMPLES` to the [FATE sample directory](../upstream/fate/README.md#add-the-official-samples).

```sh
python3 ports/ffmpeg/wav/check.py "$STOCK" "$CHECKED" --samples "$SAMPLES" --out "$WORK/wav-media"
python3 ports/ffmpeg/wav/demux/check.py "$STOCK" "$CHECKED" --out "$WORK/wav-read"
python3 ports/ffmpeg/wav/mux/check.py "$STOCK" "$CHECKED" --out "$WORK/wav-write"
python3 ports/ffmpeg/wav/mux/peak_check.py "$STOCK" --out "$WORK/wav-peak"
```
