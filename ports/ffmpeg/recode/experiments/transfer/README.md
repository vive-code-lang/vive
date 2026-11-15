# Passing an owned video frame between workers

This experiment transfers one checked `RecodePicture` at a time through a capacity-one queue.

The native witness uses real FFmpeg `AVFrame` objects with three separately allocated Y, U and V planes. It checks the original frame address, plane pointers, underlying buffer identities, contents and exactly one release callback per plane.

## Run it

Use the Core build for the revision being tested and a configured FFmpeg 8.1.1 build containing `ffprobe` and its static libraries. From the repository root, with the paths in `CORE_BIN` and `FFMPEG_BUILD`, run

```sh
python3 ports/ffmpeg/recode/experiments/transfer/check.py \
  --bin-dir "$CORE_BIN" --ffmpeg-build "$FFMPEG_BUILD" --sanitizer address
python3 ports/ffmpeg/recode/experiments/transfer/check.py \
  --bin-dir "$CORE_BIN" --ffmpeg-build "$FFMPEG_BUILD" --sanitizer thread
```

The [recorded macOS run](macos-arm64.json) identifies its compiler and FFmpeg build. The runner builds in a temporary directory. It appends fixture bindings to a copy of the encoder module, which declares the opaque `RecodePicture`. Only that copy receives a foreign-module grant. AddressSanitizer and UndefinedBehaviorSanitizer instrument the generated procedures and C harness in the first command. The second instruments them with ThreadSanitizer. Both link the supplied FFmpeg libraries.

## What runs

- [mailbox.vive](mailbox.vive) builds a capacity-one mailbox from ordinary generic `slots<T>`. A refused send leaves the item with its caller. Closing a nonempty mailbox returns the mailbox. The sequential client drains a queued item on cancellation and explicitly retires the sender's rejected item. The same client runs in the reference interpreter with two owned allocations per picture, and in native code with real frames. Five forced reference allocation failures, nine native ownership cases and eleven rejected source or native-entry probes exercise these boundaries.
- [threaded.vive](threaded.vive) controls one sender and one receiver on different pthreads. A successful offer moves the whole original frame. A blocked offer retains its frame if the receiver cancels. Closing the receiver atomically takes a queued frame, which checked code then retires. One test waits until the sender has actually blocked on the full slot before receiving. When another test cancels at that point, the receiver retires the queued frame and the sender retires the frame it still holds. A third closes before the sender starts.
- [handoff.c](handoff.c) provides the mutex, condition variable, one-shot thread-bound endpoint claims, worker start and join. [frames.c](frames.c) allocates and audits the actual FFmpeg frames. The released video encoding and decoding command is separate. The serial command at `a096baad` emitted 44,185 bytes of C for `recode_mpeg4` and reused one frame shell across its decoder and encoder. This fixture exercises ownership and synchronization in two checked callbacks. Measuring media throughput requires the full command.

The generic mailbox has one affine owner. A caller cannot give that owner to both workers. The existing [native FIFO](../../../../../core/runtime/channel.h) and checked `fork` run a separate word relay in the test. That FIFO stores a word and can discard it on receiver close. The [mobile transfer model](../../../../../core/Vive/MobileTransit.lean) proves custody for a modeled heap-bank transfer. The typed Core frontend used by `RecodePicture` currently admits neither that `fork` instruction nor a foreign leaf with a resource argument. The experiment crosses that boundary using one concrete, host-authenticated frame type and a closed pair of worker procedures.

The [pending-read binding](../../../../../core/examples/resource/pending-read.vive) already represents cancellation and join with distinct opaque types around a particular native worker. A reusable channel for owned frames would need a way to start a fixed checked procedure with explicitly transferred inputs, a join obligation that survives cancellation, and a channel whose close returns or settles every queued resource. A resource declaration would also need to say when moving it to another thread is valid. Native file-identity state and thread-local codec context make that decision significant for this application.
