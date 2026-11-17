# Audio crystalizer

The checked filter sharpens an audio signal by adding a scaled difference
from the preceding sample. A negative intensity selects the inverse filter,
which feeds the previous unmodified result into the next sample. Clipping
affects the output after that history update. A disabled interval uses zero
intensity while continuing to update history and apply the requested clipping.
[Sample arithmetic](samples.vive) · [Frame processing](frame.vive)

FFmpeg supplies the AVFrame buffers, registration, live options and slice
executor. Each planar channel can run independently. A packed frame is
processed as one interleaved plane with a history cell per channel.

From the repository root, set `archive` to the pinned FFmpeg 8.1.1 source
archive and run the stock and selected filters.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.crystalizer.build stock --out /tmp/crystalizer --archive "$archive"
python3 -m avfilter.crystalizer.build vive --out /tmp/crystalizer --archive "$archive"
python3 -m avfilter.crystalizer.check /tmp/crystalizer/stock/ffmpeg /tmp/crystalizer/vive/ffmpeg --api
```

The registered checks cover packed and planar float and double PCM, both
directions, clipping, timeline transitions, live controls, NaNs, signed zero,
ten-channel extended data and short final frames. The public API fixture
checks that writable input is reused, shared input remains readable, metadata
is copied and an output allocation failure releases the frame.
