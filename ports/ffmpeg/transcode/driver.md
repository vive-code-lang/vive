# Checked video decode loop

[driver.vive](driver.vive) implements the control flow for rawvideo and QOI output. Its entry takes a pixel-format code (0 for RGB24 or 1 for YUV420P) and a maximum frame count. It publishes the count only after all close operations succeed. `UINT64_MAX` selects the full stream. Zero opens and validates the first video decoder, creates the empty output, and reads no packets.

Vive inspects stream indices in input order and selects the first video stream for `0:v:0`. It unreferences packets from every other stream. Each selected decoder frame must already have the requested pixel layout. Frames leave in decoder display order, without frame-rate duplication or pixel conversion.

## Ownership

[media.vive](media.vive) is the sole module granted native authority. Its public types hide native handle addresses. Each nonzero-limit scan allocates one reusable packet shell and one reusable frame shell.

| Operation | Success | Refusal |
| --- | --- | --- |
| Read an `EmptyPacket` | Returns a populated `Packet` and its stream index | Returns `EmptyPacket` and a reason |
| Submit a `Packet` | Returns a `SentPacket`, which can only be released | Returns the same pending `Packet` and a reason |
| Release a skipped, pending, or sent packet | Returns `EmptyPacket` | Returns `EmptyPacket` |
| Receive into an `EmptyFrame` | Returns a populated `Frame` | Returns `EmptyFrame` and a reason |
| Write a `Frame` and release it | Returns `EmptyFrame` | Returns `EmptyFrame` |

The native reasons are 0 for EOF, 1 for `EAGAIN`, and 2 for a hard failure. The adapter promises that unref returns an empty native shell even when it reports an error after release. The checker enforces custody across these exits. The native ABI, codec behavior and OS writes remain trusted.

For QOI, the writer borrows the received RGB frame until the synchronous encoder returns. It checks the lowest visible address and last visible byte against the frame's `AVBufferRef`, then passes the checked encoder the stride magnitude and row direction. The filtered path supplies tightly packed RGB from the checked row transform. The writer reuses scratch for the packed filter result and encoded packet; an RGB24 QOI packet needs at most four bytes per pixel plus 22 header and trailer bytes. Only a successful encoder call supplies a length to the image2pipe write. The driver then releases the decoded frame through the same custody transition as raw output.

## Backpressure and EOF

The driver submits consecutive packets until the decoder reports `EAGAIN`. It retains the pending packet, receives and writes one frame to make progress, and retries the same packet. The successful send creates a `SentPacket` that cannot be sent again. Reaching the frame limit during this retry releases the pending packet and stops. A receive refusal immediately after send `EAGAIN` is an error instead of a polling loop.

At clean demux EOF, Vive writes all currently available frames, sends the decoder a null packet, and receives delayed frames through decoder EOF. If the flush itself reports `EAGAIN`, Vive must receive a frame before retrying it. A hard read or send failure emits only frames the decoder can already return and still reports failure. A write failure may leave a visible byte prefix. The driver releases frame and packet shells, closes the output, closes the decoder, and closes the input. A destructor consumes its owner even when it reports failure.

The checked source uses the existing `foreign trusted nounwind` scalar ABI and adds no compiler operations. Raw media parsing, codec internals, pixel-plane serialization and file I/O stay in the linked FFmpeg libraries and host adapter.

## Checking the driver

After the [linked client setup](README.md#build-a-linked-client), run the compiler custody check and the decoder comparison from the repository root. Only the second command requires FFmpeg.

```sh
python3 ports/ffmpeg/transcode/custody_check.py --report "$WORK/transcode-custody.json"
python3 ports/ffmpeg/transcode/check.py --stock-build "$STOCK" --ffmpeg-build "$FFMPEG_BUILD" --report "$WORK/transcode.json"
```

The first command checks the source ownership rules; the second builds or accepts the public and diagnostic clients and tests actual decoder behavior. Use `--public` and `--diagnostic` to test binaries already built from the intended revision.
