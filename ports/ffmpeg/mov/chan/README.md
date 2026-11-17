# QuickTime `chan` layouts

`--enable-libvive-qt-chan` enables the shared `chan` reader used by MOV, AIFF and CAF and the writer used by AIFF and CAF. MP4’s `chnl` atom has its own [ISO channel configuration and speaker-position rules](../chnl/atom.vive).

The [reader](read.vive) handles three wire forms. An explicit description lists speakers in stream order. A bitmap supplies a native channel mask. A named tag identifies an ordered layout in the [registry](layout.vive). The reader reconciles each form with the stream’s channel count, applies FFmpeg’s strictness setting, and matches FFmpeg’s byte consumption on short input or allocation failure. The same registry supplies the native MOV muxer’s codec preference lookup. The [writer](write.vive) picks the first matching mask or emits a bitmap.

Compare two FFmpeg 8.1.1 builds with MOV, AIFF and CAF enabled.

```sh
python3 ports/ffmpeg/mov/chan/check.py /path/to/stock /path/to/surface --out /tmp/qt-chan-check
```

The native probe compares layouts, codec preferences, diagnostics, allocation results, stream positions and serialized headers against pristine FFmpeg.
