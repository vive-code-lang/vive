# IPFS and IPNS gateway protocols

`gateway.vive` resolves `ipfs://` and `ipns://` through FFmpeg's HTTP transport. It first tries the `gateway` option, then `IPFS_GATEWAY`, then the gateway configuration file. It preserves the source release's path rules. For example, `IPFS_PATH=/some/path/` reads `/some/path/gateway`, while the environment value `/some/path` leads to `/some/pathgateway`.

The adapter performs environment and file access, opens the resolved URL with the original flags, options and protocol restrictions, and forwards reads, seeks and closes to that child. M5 qualification used the system TLS backend, which FFmpeg requires to register the gateway protocols even when the gateway itself uses plain HTTP.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build). Select `--enable-libvive-url-gateway` in the candidate for [`libavformat/ipfsgateway.c`](ffmpeg.patch).

`python3 ports/ffmpeg/avformat/protocols/gateway/check.py "$OUT"` runs both original and Surface-backed registries against a local HTTP gateway. It verifies the exact HTTP path, ranges, reads, relative configuration paths, invalid inputs, and output from the real `ffmpeg` command.
