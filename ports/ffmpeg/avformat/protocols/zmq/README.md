# ZeroMQ URLs

The Surface protocol subscribes readers, publishes writers, polls with FFmpeg's
interrupt and timeout policy, and reports truncated messages. A read/write URL
keeps both sockets until close. The ABI adapter calls libzmq and the monotonic
clock.

Run `python3 ports/ffmpeg/avformat/protocols/zmq/check.py BUILD` against stock
and checked FFmpeg builds with libzmq enabled. A native XPUB peer observes the
subscription before sending. A SUB peer verifies the publisher's message.
The checks also send data through FFmpeg, cover empty and oversized records,
and exercise both directions on one checked URL.
