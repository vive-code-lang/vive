# Audio frame filters

FFmpeg 8.1.1 calls the checked procedures in [frames.vive](frames.vive) from five registered filters.

| Filter | Surface responsibilities |
| --- | --- |
| `asetnsamples` | Select frame or sample consumption, pad short tails, honor live size and timeline changes, propagate demand and link status. |
| `apad` | Convert duration to sample count, account for the requested stream or silence length, schedule silence at EOF and advance its timestamps. |
| `asetrate` | Negotiate the sample rate, choose the clock and rescale timestamps while forwarding the input buffer. |
| `aformat` | Terminate and negotiate the configured sample-format, sample-rate and channel-layout lists in order. |
| `acopy` | Acquire a fresh frame, copy properties and samples, and transfer or release each owned shell on each exit. |

The native adapters access FFmpeg link and frame structures and call its graph, allocation, sample-copy and format-list APIs. An unconstrained `aformat` forwards its input. When a format constraint requires conversion, FFmpeg can insert its usual resampler. The separate `anull` registration uses FFmpeg's default audio pads and has no filter-specific callback.

From the repository root, set `FFMPEG_TAR` to the pinned FFmpeg 8.1.1 archive and run the following commands.

```sh
export PYTHONPATH=ports/ffmpeg
work=/tmp/vive-audio-frames
python3 -m avfilter.audio_frames.build stock --out "$work" --archive "$FFMPEG_TAR"
python3 -m avfilter.audio_frames.build vive --out "$work" --archive "$FFMPEG_TAR"
python3 -m avfilter.audio_frames.check "$work/stock/ffmpeg" "$work/vive/ffmpeg" --public-frames
```

The Apple M5 Max run matched 114 raw PCM and FRAMECRC outputs, including 486 frame records and seven refusals. Five public AVFilter cases also compared frame metadata and observed which filters reused or replaced the input buffer. A separate candidate case queues a smaller size while consuming a frame. Surface preserves the samples already consumed and applies the smaller size on the next request.
