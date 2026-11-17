# Audio and video frame metadata

`ametadata` and `metadata` share one [Surface implementation](metadata.vive).
It validates options, selects frames, changes or enumerates dictionary entries,
and decides which names and values to print. It implements exact, prefix and
suffix byte comparisons, FFmpeg's epsilon comparisons in binary32, and
integer truth conversion for expression results. Selected frames keep their
original buffers and timestamps.

The adapter supplies FFmpeg dictionaries, expression parsing and evaluation,
the host's `scanf` numeric grammar, logging, AVIO and frame delivery. File
and pipe output use `avio_vprintf` so a long metadata entry is written in
full. FFmpeg 8.1.1's original file writer passed the untruncated length from
`vsnprintf` to a write from its 128-byte buffer. The long-value tests derive
expected bytes from the original log's frame headers and the supplied value.

Set `archive` to the pinned FFmpeg source archive. From the repository root,
build both executables and compare their public behavior.

```sh
export PYTHONPATH=ports/ffmpeg
python3 -m avfilter.frame_metadata.build stock --out /tmp/metadata --archive "$archive"
python3 -m avfilter.frame_metadata.build vive --out /tmp/metadata --archive "$archive"
python3 -m avfilter.frame_metadata.check /tmp/metadata/stock/ffmpeg /tmp/metadata/vive/ffmpeg --api
```
