# Device registration and dispatch

FFmpeg exposes a capture device as an input format and a playback device as an output format. If a device is missing from the list, check what the paired binaries registered. If the device is listed but opening it fails or the first packet differs, check the platform driver.

## Compare device behavior without hardware

Use the [paired FFmpeg build](../libraries.md#choose-the-build) with `lavfi` enabled. From the Vive root, use `STOCK` and `CHECKED` for the two **build directories**, including their static libraries, configured sources and tools.

```sh
python3 ports/ffmpeg/avdevice/check.py --stock "$STOCK" --vive "$CHECKED"
python3 ports/ffmpeg/avdevice/lavfi/check.py --stock "$STOCK" --vive "$CHECKED"
```

The first check links the [C client](api_client.c) against each build. It enumerates registered audio and video descriptors without opening a device. Its synthetic callbacks also exercise control messages, option handling, partially constructed lists and allocation failure. On agreement it prints the matching trace. Look for `lavfi registration 1 audio 1 video 1`.

The second check opens [generated filter graphs](lavfi/check.py) as devices through the actual `ffprobe` and `ffmpeg` binaries. It compares stream order, packet timestamps and checksums, including a graph that assigns video to `out0` and audio to `out1`. On agreement it prints a JSON row per valid graph with the stream count, packet count and size of the frame checksum output. This exercises [graph setup](lavfi/graph.vive) and [packet delivery](lavfi/packet.vive) with synthetic media.

## Find a device driver

Each driver guide identifies the operations that run in Surface and the fixture that supplies its device calls. Choose a build with the corresponding platform API or development library available. Use `"$CHECKED/ffmpeg" -devices` to inspect the configured list.

| Device | Follow the operation |
| --- | --- |
| ALSA | [Negotiate format, period size and channel order](alsa_driver/README.md), then [capture, recover from an overrun or submit audio](alsa/README.md). |
| PulseAudio | [Discover sources and sinks](pulse_context/README.md), then [assemble and play fragments](pulse/README.md). |
| Video4Linux | [Select the input and negotiate its format](v4l2control/README.md), [capture and release mapped buffers](v4l2capture/README.md), or [submit a frame](v4l2/README.md). |
| Linux framebuffer | [Capture, clip or pan a mapped rectangle](fbdev/README.md). |
| Apple AVFoundation | [Select and open a session](avfoundation_input/README.md), then [read audio or video packets](avfoundation/README.md). |
| Apple AudioToolbox | [Schedule playback and reuse queue buffers](audiotoolbox/README.md). |
| Other audio devices | [OpenAL capture](openal/README.md), [OSS capture and playback](oss/README.md), [sndio capture and playback](sndio/README.md). |
| Capture clock | [Track device ticks against wall time](timefilter/README.md). |

For a failure shared by several drivers, inspect the [registry](registry.vive), [control messages and list ownership](dispatch.vive) or [input context construction](input_context.vive). The checked procedures use FFmpeg's configured device arrays, native callbacks, dictionaries and allocator through the public C ABI. For SDL audio or video playback in the application, start at [ffplay](../play/README.md).
