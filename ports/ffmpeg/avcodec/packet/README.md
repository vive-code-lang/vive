# AVPacket

The `avpacket` provider implements the public operations, private packet list and producer-reference timestamp in FFmpeg 8.1.1's `libavcodec/packet.c`. It also supplies the AVPacket callbacks for `AVContainerFifo`.

- `packet.vive` owns borrowed views, padding, growth, references, copy-on-write and timestamp conversion. `fields.vive` defines which ABI fields to initialize, copy or acquire.
- `side.vive` manages packet-attached and standalone side data, including their different allocation and initialization rules. `names.vive` contains their labels.
- `dictionary.vive` packs and reads NUL-terminated metadata pairs. `list.vive` controls queue links, transfers and rollback. `bytes.vive` uses standard byte-range operations.

The C adapter projects FFmpeg's public structures, binds callback pointers and calls its buffer, memory, dictionary and time-base services.

Compare `check.c` with `ports/ffmpeg/avutil/compare_client.py` against stock and registered builds. It exercises payloads, side arrays, timestamps, allocation refusal, dictionaries and queues. Upstream `fate-avpacket` runs FFmpeg's own assertions.

The provider detaches an owner or queue node before invoking a finalizer. A user callback can release that owner or drain that queue recursively. A queue-copy callback that fails after acquiring a reference also releases its partial destination. Run `reentrant.c` with `owner`, `queue` and `refused-copy` to exercise these cases. The pinned stock implementation accesses freed storage in the first two and leaks the partial reference in the third.
