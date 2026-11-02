# FFplay presentation and process clocks

The historical FFplay study timed three complete commands. Each pair used the same SDL 2.32.10 dummy devices and fixture. `ffmpeg-command-play` runs the 1,024- and 4,096-sample WAVE selections and the eight-picture Y4M film using the checked `pipe-release` executable that produced the original qualification record. The original timing schedule ran one warmup and four measured blocks per arm, for 30 children. The release commands did not load the diagnostic interposer.

| M5 process wall median | Original stock / checked | Fresh stock / checked |
| --- | ---: | ---: |
| WAVE, 1,024 selected samples | 341.6 / 467.9 ms | 339.6 / 473.5 ms |
| WAVE, 4,096 selected samples | 737.7 / 868.8 ms | 737.2 / 867.8 ms |
| Y4M, eight pictures at 30000/1001 fps | 280.2 / 255.7 ms | 281.5 / 249.1 ms |

The checked WAVE player waits for two empty SDL callbacks before autoexit. Each period is 512 samples at 8 kHz, or 64 ms. On the 4,096-sample control, the fresh capture showed eight payload callbacks from each player and two additional silent callbacks from the checked player. Both outputs contained all 4,096 input samples. This drain explains the roughly 130 ms whole-process difference on the bounded audio selections. The clock includes real-time playback and teardown, so it cannot estimate decoder throughput. [Checked drain](../../../../ports/ffmpeg/play/timing.vive) · [Historical release clock](../../../../ports/ffmpeg/play/results/timing.json)

## Qualification observations

The six original release and sanitizer reports on the M5 and Linux retain these fields. Each table count is the number of values across those reports.

| Field | Count | Meaning |
| --- | ---: | --- |
| `expected_pts` | 624 | Fixture-derived media positions for accepted pictures. |
| `stock_texture_offsets_us`, `vive_texture_offsets_us` | 624 per player | Monotonic offsets from the first captured texture upload. The interposer records a completed SDL update after copying/writing the pixel witness. The grader compares the first-to-last interval with the source frame rate. |
| `paused_us` | 12 | Time between injected pause and resume. The same trace checks silent callbacks during pause and resumed nonzero PCM. |
| `remained_open_until_quit_us` | 12 | Device-open to injected quit for the default EOF behavior. |
| `nominal_audio_us`, `quit_after_ms` | 12 each | The fixture's 64 ms audio duration and the scheduled 450 ms quit delay. |
| Checked audio / stock master clock seconds | 42 / 83 | Public media positions sampled from each player's status output. |
| `initial_silence_frames` | 444 | Number of device sample frames preceding the first matching PCM. |

The capture also reads the rendered RGBA surface before the real `SDL_RenderPresent` call. The reported texture offsets identify uploads. Their tolerance permits scheduler and instrumentation overhead. The expected media positions, device observations and pixel comparisons each grade a different aspect of playback. [Interposer](../../../../ports/ffmpeg/play/capture.c) · [Video grader](../../../../ports/ffmpeg/play/video_check.py) · [Interaction and media-clock grader](../../../../ports/ffmpeg/play/control_check.py)

The fresh Mac replay used the original normal and sanitized players for both native-sws and checked-color rendering. Each stock/checked pair produced the same complete RGB texture and RGBA display bytes on the eight-picture file and pipe. Across four roles this grades 64 pictures, 107,136 RGB bytes and 138,240 display bytes per player. The Linux qualification fields above come from the original reports. Separate studies `ffmpeg-command-play-clock` and `ffmpeg-command-play-refresh` time presentation intervals, and `ffmpeg-port-ffplay-callbacks` measures linked callback operations. [Fresh observations and process rows](playback-telemetry.json)

```sh
python3 benchmarks/studies/ffmpeg/diagnostics/playback_telemetry.py
python3 benchmarks/studies/ffmpeg/diagnostics/playback_telemetry.py \
  --cache /path/to/ffplay-workload --artifacts /tmp/ffplay-observations \
  --output /tmp/ffplay-observations.json
./benchmarks/bench study ffmpeg-command-play -- --cache /path/to/ffmpeg-cache
```

The first command grades the tracked reports and requires no retained binaries. The second expects the original Mac player, capture-shim and SDL layout. The timed command uses the parent cache containing `ffplay-workload`. [Original build and playback qualification](../../../../ports/ffmpeg/play/README.md)
