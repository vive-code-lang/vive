# Thread-message queues

`queue.vive` owns initialization and rollback, per-direction waits and errors,
element disposal, flushing and destruction. A send error immediately stops
writes. A receive error is returned after the caller has drained the ring.
The C adapter maps the queue to FFmpeg's native mutex, condition variables,
FIFO and user-supplied destructor. The same checked workers back builds
configured without threading.

Run `avutil/compare_client.py` on `check.c` with stock and Surface build
directories. The client exercises error delivery, allocation failure, ring
wrap, destructor replacement and concurrent producers and waiters. Upstream
also supplies `fate-api-threadmessage`.
