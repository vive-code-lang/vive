# QuickTime `chan` layouts

`--enable-libvive-qt-chan` enables the shared `chan` reader used by MOV, AIFF and CAF and the writer used by AIFF and CAF. MP4’s `chnl` atom has its own [ISO channel configuration and speaker-position rules](../chnl/atom.vive).

The [reader](read.vive) handles three wire forms. An explicit description lists speakers in stream order. A bitmap supplies a native channel mask. A named tag identifies an ordered layout in the [registry](layout.vive). The reader reconciles each form with the stream’s channel count, applies FFmpeg’s strictness setting, and matches FFmpeg’s byte consumption on short input or allocation failure. The [CAF and AIFF writer](write.vive) picks the first matching mask or emits a bitmap.

The [MOV selector](select.vive) tries a codec’s preferred tags against the same ordered speaker registry, then considers a native bitmap or explicit labels. The [MOV atom writer](emit.vive) handles mono track overrides, writes each channel description and patches the atom size. Its allocation and unsupported-layout results reach the native callback.

Compare two FFmpeg 8.1.1 builds with MOV, AIFF and CAF enabled.

Use the [paired build directories and scratch path](../../libraries.md#choose-the-build)
(`STOCK`, `CHECKED` and `WORK`) from the repository root.

```sh
python3 ports/ffmpeg/mov/chan/check.py "$STOCK" "$CHECKED" --out "$WORK/qt-chan-check"
python3 ports/ffmpeg/mov/chan/movie_check.py "$STOCK" "$CHECKED" --out "$WORK/qt-chan-movie"
```

The probes compare layouts, codec preferences, diagnostics, allocation results, stream positions and serialized atoms against pristine FFmpeg. The MOV probe calls the private atom writer in each configured source through a test-only shim.
