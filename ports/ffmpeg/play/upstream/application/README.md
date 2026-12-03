# FFplay application

`application.vive` runs the upstream player's process entry. It parses startup options through FFmpeg, chooses the SDL subsystems and window flags, selects a Vulkan or SDL renderer, and opens the input before entering the event loop. It preserves FFplay's diagnostics, return codes, and software fallback. The host adapter binds the SDL and FFmpeg calls and their native arguments. `help.vive` prints the usage and help sections through the same FFplay option table.

Run the real command and controlled startup failures against matching FFmpeg builds with SDL enabled.

Use the variables from the [paired player setup](../README.md#build-and-compare).

```sh
python3 ports/ffmpeg/play/upstream/application/check.py \
  --stock "$STOCK/ffplay" --vive "$VIVE/ffplay" --sdl-prefix "$SDL_PREFIX" \
  --out "$WORK/application"
```

The comparison covers process exits, headless and window modes, preexisting SDL environment settings, renderer selection, malformed Vulkan options, and refusals from SDL and stream setup. The [renderer qualification](../renderer/README.md) exercises live devices and pictures.
