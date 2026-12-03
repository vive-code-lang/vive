# AMQP

FFmpeg's `amqp` protocol uses rabbitmq-c to connect to an AMQP 0-9-1
broker. [amqp.vive](amqp.vive) handles URL defaults and decoding, connection
and channel setup, exchange binding, message delivery, truncation and cleanup.
[amqp_native.h](amqp_native.h) supplies rabbitmq-c calls and FFmpeg's socket
wait. A read checks the library's queued frames and buffered data before
waiting on the socket, so a second delivery can be read without another
publisher waking the file descriptor.

From the Vive root, set `OUT` to the directory containing the [paired builds](../../../libraries.md#choose-the-build).

Configure the paired FFmpeg build with `--enable-librabbitmq` and the
`libamqp` protocol. Add `--enable-libvive-url-amqp` for the Surface adapter.
The data demuxer, data muxer, file and pipe protocols support the CLI checks.
The protocol adds no dependency to a build that omits RabbitMQ.

The registered differential uses an independent Python Pika client and a live,
private broker. Give it an owner-readable file containing the broker URL.

```sh
python3 ports/ffmpeg/avformat/protocols/amqp/check.py "$OUT" --url-file PRIVATE_FILE
```

It checks exchange routing, the content type, transient and persistent delivery,
empty and truncated messages, read timeouts, virtual host and bind failures,
buffered deliveries and command-line input/output.
