# AVPacket

With `--enable-libvive-avpacket`, FFmpeg 8.1.1 uses checked procedures for
the public packet operations in `libavcodec/packet.c`, the private packet
list, producer-reference timestamps and the AVPacket callbacks for
`AVContainerFifo`. The C adapter projects FFmpeg's structures, binds
callbacks and calls its buffer, allocator, dictionary and time-base services.
[Registration](../../upstream/packages/avpacket.py) · [Adapter](avpacket_api.h)

| What you are tracing | Source |
| --- | --- |
| Borrowed views, padding, growth, references, copy-on-write or timestamp conversion | [Packet operations](packet.vive) · [Fields to initialize, copy or acquire](fields.vive) · [Byte copies](bytes.vive) |
| Attaching side data to a packet or allocating a standalone side-data array | [Side-data operations](side.vive) · [Type names](names.vive) |
| Packing metadata as NUL-terminated key/value pairs | [Dictionary conversion](dictionary.vive) |
| Transferring a packet to a queue or undoing a failed transfer | [List and FIFO operations](list.vive) |

## Check references and metadata

Use the [paired AVPacket client command](../../libraries.md#compare-a-public-c-client)
to compare payloads, side arrays, timestamps, allocation refusals, dictionaries
and queues. Run `make -C "$CHECKED" fate-avpacket` for FFmpeg's own packet
assertions. [Public client](check.c)

## Check a finalizer that reenters the packet API

When a user finalizer releases the same packet or drains the same queue,
the provider detaches the owner or queue node before invoking the finalizer.
When a queue copy acquires a reference and then refuses, the provider
releases the partial copy. The pinned upstream implementation uses freed
storage in the two reentrant cases and leaks the reference in the refused
copy. Exercise these three cases on the checked build with the
[reentrant client](reentrant.c).

From the repository root, use the [paired build paths](../../libraries.md#choose-the-build).
The client links with the checked build's FFmpeg flags and libraries.

```sh
PYTHONPATH=ports/ffmpeg python3 - "$CHECKED" "$WORK/reentrant" <<'PY'
from pathlib import Path
import sys
from upstream.registered_client import link_client

source = Path("ports/ffmpeg/avcodec/packet/reentrant.c").resolve()
link_client(Path(sys.argv[1]).resolve(), source, Path(sys.argv[2]).resolve())
PY
"$WORK/reentrant" owner
"$WORK/reentrant" queue
"$WORK/reentrant" refused-copy
```

For each case the client must report `1 callback, empty=1` and exit 0.
This checks that the finalizer runs exactly once and the queue has released
both its head and tail.
