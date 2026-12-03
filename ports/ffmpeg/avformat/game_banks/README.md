# FMOD Sample Bank and RedSpark

The registered FSB3/FSB4 reader parses sample descriptions, loads DSP coefficients and builds PCM, ADPCM and XMA2 packets. RedSpark decrypts its 4 KiB header in Surface, selects the channel coefficient tables and stops at the declared sample count. Both readers deliver packets to the normal FFmpeg decoders. [FSB](fsb.vive) · [RedSpark](redspark.vive)

The FSB4 reader supplies the XMA2 decoder with the number of streams, sample count and FMOD block size. FFmpeg 8.1.1’s FSB reader leaves its decoder descriptor empty. The check wraps real three-channel XMA2 packets in all four supported FSB4 XMA descriptors and compares PCM with the pinned WAVE reader. For FSB3 DSP streams, a missing coefficient table refuses the header instead of publishing uninitialized memory. [FMOD format reference](https://github.com/vgmstream/vgmstream/blob/master/src/meta/fsb.c)

Use the [paired build paths](../../libraries.md#choose-the-build) and run from the Vive root. Set `SAMPLES` to the root of your [FATE sample tree](../../upstream/fate/README.md).

```sh
python3 ports/ffmpeg/avformat/game_banks/check.py \
  --stock "$STOCK" --vive "$CHECKED" --samples "$SAMPLES"
```

The check compares files, pipes, forced read errors and probe prefixes. The optional sample directory supplies [RedSpark](https://fate-suite.ffmpeg.org/redspark/) for the upstream FATE target and [XMA2](https://fate-suite.ffmpeg.org/xma2/) for multistream playback. If the stock release retains only executable files, pass an unmodified build of the same revision with `--stock-sdk` to link the callback client.
