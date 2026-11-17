# Icecast source protocol

`icecast.vive` selects the upload method, HTTP options, source credentials and metadata headers. It validates the mountpoint and classifies the first write for FFmpeg's content-type diagnostics. The C adapter uses the shared FFmpeg URL parser, HTTP transport, dictionary, allocator and log.

`python3 ports/ffmpeg/avformat/protocols/icecast/check.py BUILD` compares the registered callbacks with stock against a local Icecast source receiver. It records the HTTP request and exact uploaded bytes for PUT, legacy SOURCE, TLS, credentials and option overrides, plus refused requests and first-write format warnings. The CLI cases send a binary media payload through FFmpeg itself.
