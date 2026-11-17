# Pooled container FIFO

The `container-fifo` provider implements FFmpeg 8.1.1's AVContainerFifo API for arbitrary user objects. It builds a growing AVFifo of references to objects from an AVRefStructPool. Reads consume an entry before calling the transfer callback. A failed write releases the acquired object back to its pool. The built-in AVFrame and AVPacket factories use the same queue.

The checked transfer holds a queue reference across callbacks. If a callback frees its queue, the owner becomes empty immediately and the existing operation finishes before the ring and pool are destroyed. A reset callback can also drain more entries from the same queue.

Run `check.c` against stock and registered builds with `ports/ffmpeg/avutil/compare_client.py`. The public client compares dynamic growth, allocation refusal, callback order and flags, and the FFmpeg packet and frame factories. On the candidate, the optional arguments `alloc`, `write`, `read`, `drain`, `free-reset`, `free-object` and `nested-drain` check synchronous release and nested draining. The pinned stock implementation accesses freed storage in the six release cases and aborts the nested drain.
