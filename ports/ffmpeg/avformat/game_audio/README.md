# Game-audio containers

The registered MSF, MUSX, GENH and RSD demuxers run checked Surface code for format identification, header parsing and packet boundaries. Their host bindings provide FFmpeg streams, AVIO reads and seeks, packet storage and codec metadata. [MSF, MUSX and GENH](demux.vive) · [RSD](rsd.vive)

MSF handles packed PCM, PlayStation ADPCM, all three ATRAC3 frame sizes and MP3. MUSX handles versions 4, 5, 6, 10 and 201, including DAT4/DAT8 channel descriptions. GENH selects the codec, gathers per-channel DSP coefficients and deinterleaves Nintendo DSP frames. RSD handles PCM, PlayStation, Radical, Xbox and Nintendo ADPCM, and XMA2.

Two upstream behaviors matter when comparing these demuxers.

* GENH 8.1.1 reads two bytes from every channel on each DSP iteration, including files that declare a stride of one or four bytes. Surface reads the declared width. Both widths are checked against authored channel bytes and stock’s two-byte encoding of the same samples. Unavailable coefficient storage and short coefficient data return errors during header parsing.
* RSD6 carries an XMA2 configuration, a seek table and a bounded span of audio packets. FFmpeg 8.1.1 discards that configuration. Surface passes the per-stream channel descriptions to the decoder and stops at the end of the declared audio span. The test wraps the same three-channel XMA2 packets in version 3 and version 4 configurations and compares decoded PCM with stock’s WAVE reader. [RSD wire layout](https://github.com/vgmstream/vgmstream/blob/master/src/meta/rsd.c) · [Pinned WAVE reader](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavformat/wavdec.c)

Run the [registered build](../../upstream/media.md) and compare its stock and checked binaries. The command generates its ordinary inputs locally. Passing an FFmpeg sample directory also runs the upstream RSD FATE targets and compares the multistream XMA2 payload with the pinned decoder.

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/game_audio/check.py \
  --stock "$STOCK" --vive "$CHECKED" --samples "$SAMPLES"
```

The optional sample directories are [rsd](https://fate-suite.ffmpeg.org/rsd/) and [xma2](https://fate-suite.ffmpeg.org/xma2/). The report records the separate comparison with the published PCM sample. FFmpeg 8.1.1 decodes 7,680 three-channel samples through both containers. The published PCM contains 8,192 and also differs in the overlapping output.
