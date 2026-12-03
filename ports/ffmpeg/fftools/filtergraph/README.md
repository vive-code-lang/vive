# FFmpeg command filter graphs

FFmpeg 8.1.1 calls 52 checked Surface procedures from its registered
`fftools/ffmpeg_filter.o`. These procedures construct the command's filter
graphs, connect their inputs and outputs, configure libavfilter, and process
frames on scheduler threads.

| Source | Decisions |
| --- | --- |
| `bindings.vive`, `attach.vive` | Probe and commit graph bindings, resolve labelled and unlabelled inputs, prune unused internal graphs, connect streams and loopback decoders, select encoder formats and channel layouts. |
| `create.vive`, `control.vive` | Discover pads and source filters, validate simple graphs, allocate and release graph resources, deliver immediate and timed commands. |
| `configuration.vive`, `pads.vive` | Apply filter options and file-backed values, configure input and output pads, insert crop, orientation, scale, format and trim stages, replay buffered frames and close completed inputs. |
| `frames.vive`, `output.vive` | Select graph inputs, reconfigure or drop changed frames, transfer frames between graph and scheduler, choose time bases, duplicate or drop video frames, submit empty-graph encoder initialization and propagate EOF. |
| `subtitles.vive` | Paint indexed subtitle rectangles, schedule and expire subtitle canvases, handle heartbeats and queue frames while the graph is unconfigured. |

FFmpeg supplies libavfilter's parser, filter registry and filter implementations,
plus native frame and graph storage, allocator, time, logging, scheduler and
libavutil primitives. The adapters project private C fields and call those APIs.
The checked output path chooses when to record the filter timestamps carried in
each frame's `FrameData`.

Follow the [command test setup](../README.md#prepare-command-tests) to set `STOCK` and `WORK`.

```sh
CHECKED="$WORK/filtergraph"
python3 ports/ffmpeg/fftools/qualify.py --stock-build "$STOCK" --out "$CHECKED" ffmpeg_filtergraph
python3 ports/ffmpeg/fftools/filtergraph/check.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/filtergraph/check_pads.py "$STOCK" "$CHECKED"
python3 ports/ffmpeg/fftools/filtergraph/check_processing.py "$STOCK/ffmpeg" "$CHECKED/ffmpeg"
python3 ports/ffmpeg/fftools/filtergraph/check_latency.py "$STOCK" "$CHECKED"
```

The latency check observes the two filter timestamps on real output packets and
compares the transferred pixels with an independently calculated two-graph
result. See the [qualification receipt](qualification.json) for the results.
