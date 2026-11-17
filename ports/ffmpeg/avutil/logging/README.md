# Logging

FFmpeg accepts custom log callbacks and supplies a default callback for stderr. `routing.vive` selects the callback, applies a class's level offset, and preserves the caller's once-state across reentrant calls. `format.vive` builds the parent, object, severity, message and time sections through the public AVBPrint ABI. The public line formatter concatenates the first four sections and reports the required length even when the destination truncates the text.

The default callback serializes its history with FFmpeg’s mutex. `default.vive` filters severity and tint before formatting, compares the first 1,023 bytes to the preceding line, and reports repeated messages when they end. `terminal.vive` handles control-character replacement, color selection, ANSI prefixes and UTF-16 conversion for a Windows console. The C adapters supply native variable arguments, localized calendar formatting, class and callback pointers, atomics and terminal operations.

Run the public output comparison with two configured builds. It tests continuation state and formatting on pipes and real pseudo-terminals, including forced colors, 256 colors and repeated lines.

```sh
python3 ports/ffmpeg/avutil/logging/check.py --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-logging
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/logging/routing_check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-log-routing
```
