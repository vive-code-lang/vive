# Device registration and dispatch

Surface implements libavdevice registration, audio/video category iteration, control-message routing, source and sink enumeration, option application, list ownership and input-context construction. The public FFmpeg C ABI stays in place. The configured device arrays, native callbacks, dictionaries and allocation primitives are supplied by FFmpeg. [Registry](registry.vive) · [Dispatch](dispatch.vive) · [Input context](input_context.vive)

Run the native API differential against two complete FFmpeg 8.1.1 build directories. It exercises synthetic descriptors, payload identity, successful and partially allocated failing lists, an absent callback, invalid options and allocation refusal. The registration check enumerates compiled format descriptors without opening any platform device.

```sh
python3 ports/ffmpeg/avdevice/check.py --stock /path/to/stock --vive /path/to/vive
python3 ports/ffmpeg/avdevice/lavfi/check.py --stock /path/to/stock --vive /path/to/vive
```

The lavfi source opens a libavfilter graph and publishes its outputs as device streams. Its tests use generated audio and video. FFmpeg 8.1.1 uses SDL in [ffplay](../play/).
