# AVBuffer references and pools

Surface owns when a reference is acquired, detached, copied, resized or released. On a failed allocation the caller retains its old reference. A shared or sliced view becomes writable by copying its visible bytes into a fresh buffer. Replacing the same underlying allocation updates the view without changing the reference count. Replacing an unrelated allocation clears the destination before its old finalizer runs.

The adjacent `buffer_pool` module owns the order of cache removal, allocation, publication and teardown. References still held by callers keep the pool alive after `av_buffer_pool_uninit`. The adapters supply FFmpeg's allocator, native pointer fields, atomic reference counts, mutexes and user callbacks. Checked byte procedures perform payload copies and zeroing.

The stock and Surface public clients can be compared directly.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/buffer/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-buffer-check
```

The client exercises sliced references, failed copy-on-write, allocation limits, finalizer ordering, concurrent pool borrowing on pthread builds, and destruction after the final outstanding reference returns.
