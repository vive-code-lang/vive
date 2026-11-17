# Allocation and resizing

`allocation.vive` implements FFmpeg’s public allocation policies. It checks element-count products before allocating, applies the configured size ceiling, and chooses how much capacity to reserve when a buffer grows. A failed `av_realloc_array` leaves its argument owned by the caller. `av_realloc_f` releases it. The pointer-slot variants update the caller’s pointer on both success and failure.

The dynamic-array APIs share one append operation. It grows storage at powers of two and distinguishes pointer elements from inline data. The public entry point selects whether an allocation failure clears the table. Strings and byte arrays use the same checked copy worker, with an explicit terminator for strings. Configured memory poisoning covers new allocations and unsupplied inline elements.

The C adapter calls the platform’s aligned allocator, reallocates and releases native pointers, reads the atomic allocation limit, and accesses caller-owned C pointer and count slots. `av_memcpy_backptr` has its own [Surface provider](../backptr/).

Compare allocation, refusal, content and capacity through the public FFmpeg headers with two configured builds.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/memory/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-avmemory
```
