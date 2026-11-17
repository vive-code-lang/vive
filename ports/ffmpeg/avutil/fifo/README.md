# Generic and audio FIFOs

The generic FIFO stores elements of any width. Surface computes readable and writable spans, chooses the requested growth, moves a wrapped prefix into the expanded ring, and advances cursors after direct or callback transfers. A callback can grow the queue or pass its borrowed span into another FIFO operation. Every callback gets a fresh view of the live allocation. When a nested transfer borrows the ring itself, Surface moves bytes within one writable view.

The audio FIFO in the adjacent `audio_fifo` module owns one generic FIFO per plane. Surface creates and releases those handles, resizes each live plane, and computes offsets and counts for writes, reads, peeks and drains. The adapters provide FFmpeg's allocation and callback ABI and publish scalar state to its opaque handles.

The combined FFmpeg build enables `--enable-libvive-fifo` and `--enable-libvive-audio-fifo`. Compare partial callbacks, callback errors, reentrant growth, aliased transfers, packed and planar reads, and allocation refusal through the public APIs with the following command.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/fifo/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work "$TMPDIR/fifo"
```

The official upstream tests are `fate-fifo` and `fate-audio_fifo`.
