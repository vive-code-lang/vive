# FFplay presentation and playback

These Surface procedures run in the upstream FFmpeg 8.1.1 SDL player. Its filter graphs produce the audio and video frames. The frame scheduler chooses when to present them, retries after a seek, drops late frames, and steps or pauses the player. SDL and the optional Vulkan renderer operate on the same FFmpeg frames and textures. The standalone Surface player has its own entry point and supported input set. [Standalone player](../README.md)

| Path through FFplay | Surface code |
| --- | --- |
| Parse input, codec, sync and display options | [Input and codec options](options.vive), [display modes](modes.vive) |
| Select a queued picture, set its clock, retire subtitles, schedule a display and report playback status | [Frame scheduler](scheduler.vive), [picture queue](picture.vive), [subtitle retirement](retire.vive) |
| Lay out a picture, hand it to Vulkan or upload it to SDL, and composite bitmap subtitles | [Image presentation](image.vive), [bitmap upload](bitmap.vive), [YUV conversion mode](color_mode.vive) |
| Open and draw the window and fill uncovered areas | [Screen](screen.vive), [background](background.vive) |
| Select filters and pump frames through the audio and video filter graphs | [Filter list](filters.vive), [filter pump](pump.vive) |
| Fill the SDL callback, mix or silence samples and publish the device clock | [Audio callback](callback.vive) |
| Maintain the PCM ring, draw the waveform, apply the FFT window and paint spectrum columns | [Visualizer](visualizer.vive), [spectrum](column.vive), [visualization clock](visual.vive) |

The [FFmpeg patch](ffmpeg.patch) registers the checked workers in FFTools. The [private adapters](ffplay) access FFplay's structures and call SDL, FFmpeg, the AVTX transform and the Vulkan renderer. Surface owns the decisions about which operation to perform and what to do if it fails. The [clock](../clock/clock.vive) and [refresh](../refresh/refresh.vive) modules implement the numerical parts of frame timing.

## Build and compare

Follow the [paired FFplay setup](../upstream/README.md#build-and-compare) to build both executables and set `BUILD`, `SDL_PREFIX` and `WORK`. From the repository root, choose the observation you need.

```sh
python3 ports/ffmpeg/play/registered/check.py --build "$BUILD" \
  --sdl-prefix "$SDL_PREFIX" --work "$WORK/public"
python3 ports/ffmpeg/play/registered/schedule_check.py --build "$BUILD" \
  --work "$WORK/schedule"
python3 ports/ffmpeg/play/registered/visualizer_check.py --build "$BUILD" \
  --sdl-prefix "$SDL_PREFIX" --work "$WORK/visualizer"
```

The public comparison records PCM packet checksums, option errors, display pixels, bitmap subtitles and interactive pause, seek and EOF behavior. It checks spectrum arithmetic, subtitle boundaries and filter delay under all four hardware rounding modes.

The scheduler comparison runs the original picture-queue fixtures, drives the external clock across packet thresholds and checks the exact status text. It also observes frames and rectangles handed to the Vulkan API and renders the alternative per-rectangle subtitle path on real SDL. The visualizer comparison checks every sampled pixel, PCM ring position, FFT input and transformed output, including allocator, transform and texture refusals. [Original FFplay study and fixtures](../../../../benchmarks/studies/ffmpeg/reservation_products/filters/ffplay-callbacks/README.md)
