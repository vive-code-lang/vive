# VVC sample adaptive offset

FFmpeg uses the same sample adaptive offset equations for VVC and HEVC. The VVC DSP table calls the [shared Surface workers](../hevc_filter/sao.vive) for band offsets, edge classification and border restoration. The VVC [adapter](vvc_sao_adapter.h) installs all nine block-width entries and both repair modes after CPU-specific initialization. It uses VVC’s scratch pitch and supports its 8-, 10- and 12-bit frame layouts and blocks up to 128 samples wide.

The `vvc-sao` configure feature links the same native archive as `hevc-dsp`. Its standalone build prepares that archive and the pinned FFmpeg VVC decoder. Other VVC reconstruction and filter operations still use their existing implementations.

```sh
python3 ports/ffmpeg/h26x/vvc_sao/build.py stock --out /tmp/vvc-sao --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/vvc_sao/build.py vive --out /tmp/vvc-sao --archive "$FFMPEG_ARCHIVE"
python3 ports/ffmpeg/h26x/hevc_filter/check.py --vvc /tmp/vvc-sao/stock /tmp/vvc-sao/link/libvive_hevc_dsp.a
make -C /tmp/vvc-sao/vive SAMPLES="$FATE_SAMPLES" fate-vvc
```

The direct oracle compares every byte of the destination with FFmpeg’s original DSP table. It covers each band position, both pitch signs, in-place band filtering, diagonal/tile exclusions and partial final blocks.
