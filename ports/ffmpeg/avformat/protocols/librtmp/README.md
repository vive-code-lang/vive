# External librtmp adapter

FFmpeg can select the optional librtmp library for `rtmp`, `rtmpt`, `rtmps`,
`rtmpe` and `rtmpte`. [protocol.vive](protocol.vive) composes the library's
URL options, controls connection setup and cleanup, maps its stream results,
and implements FFmpeg's seek and pause conventions. Encryption, tunneling
and protocol sessions in this configuration use the selected librtmp library.
The separately selectable [native RTMP implementation](../rtmp/) uses FFmpeg's
own transport and the Surface session and packet modules.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Enable `--enable-librtmp` and FFmpeg's `librtmp` protocol registrations in
both builds, then select `--enable-libvive-external-rtmp` in the checked
build. The data and FLV demuxers and muxers, file and pipe support the CLI
checks. Run

```sh
python3 ports/ffmpeg/avformat/protocols/librtmp/check.py "$OUT"
```

The loopback fixture records connect options, pause and seek operations,
cleartext and TLS playback/publication, and publication over an HTTP tunnel.
