# LucasArts VIMA

The registered `adpcm_vima` decoder uses Surface for the ordinary and extended
sample counts, mono and stereo headers, variable-width codes, signed 16-bit
escapes and tagged `IMA4` packets. Stereo VIMA packs the two channel streams
consecutively. Tagged packets use one QuickTime IMA predictor and repeat each
sample across the output channels. Both use the IMA step sizes in
[`ima_blocks/common.vive`](../ima_blocks/common.vive).

The FFmpeg adapter lends the padded packet and allocates packed signed 16-bit
PCM through `ff_get_buffer`. Stock and checked configurations register the same
codec ID and name. The Surface source adapts Paul B Mahol's FFmpeg decoder
under LGPL 2.1 or later.

From the repository root, build both FFmpeg 8.1.1 configurations and compare
their registered libavcodec clients and command-line decoders.

```sh
python3 ports/ffmpeg/adpcm/vima/build.py stock --out "$build" --archive "$archive"
python3 ports/ffmpeg/adpcm/vima/build.py vive --out "$build" --archive "$archive"
python3 ports/ffmpeg/adpcm/vima/check.py --stock "$build/stock" --vive "$build/vive" \
  --out "$build/qualification" --sample "$samples/smush/ronin_part.znm"
make -C "$build/stock" SAMPLES="$samples" fate-adpcm-vima
make -C "$build/vive" SAMPLES="$samples" fate-adpcm-vima
```

The packet client compares samples, layouts, timestamps, errors, allocation
refusal, flush, drain and a retained frame. The CLI check decodes FFmpeg's
[Ronin sample](https://fate-suite.ffmpeg.org/smush/ronin_part.znm) from both a
file and a pipe.
