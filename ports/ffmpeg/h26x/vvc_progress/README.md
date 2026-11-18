# VVC frame progress

Each frame publishes its completed motion-vector and pixel rows. A dependent
task registers a listener for one row. It becomes ready when the published row
is strictly greater. Completing a frame publishes both channels.

[progress.vive](progress.vive) owns registration, duplicate or out-of-order
reports, ready-list construction, callback delivery and tracker lifetime.
FFmpeg supplies the typed list links, reference-counted allocation, mutex,
condition variable, atomic row counters and callback invocation.

Under the frame lock, the reporter removes every ready listener from the
pending list and restores registration order. It releases the lock before
calling out. It saves and clears each ready link first, so a callback can
re-register its listener or let an executor retire the containing task
immediately. Frame completion resolves the tracker again between channels
because a callback can replace a frame's tracker. [Native correction](native-detach-listener.patch)

FFmpeg 8.1.1 follows the listener link after its callback. AddressSanitizer
detects a heap-use-after-free when the callback frees that listener or when
an FFmpeg executor runs a task which frees its embedded listener. A second
fixture re-registers the listener during delivery. Stock skips a ready
callback and calls a pending one twice.

```sh
PYTHONPATH=ports/ffmpeg python3 -m h26x.vvc_progress.build /tmp/vvc-progress/link
python3 ports/ffmpeg/h26x/vvc_progress/check.py \
  "$STOCK_BUILD" "$CORRECTED_NATIVE_BUILD" "$SURFACE_BUILD" "$FATE_SAMPLES"
```

The checker covers immediate and queued delivery, callback reentry, tracker
replacement, partial initialization, and concurrent publication. It decodes the
maintained VVC FATE streams with four decoder threads in both corrected builds.
