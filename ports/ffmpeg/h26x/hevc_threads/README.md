# HEVC decoder contexts and frame threading

The registered HEVC software decoder initializes, copies, flushes and closes its context through [Surface](context.vive). Frame workers retain reference pictures, film-grain planes and parameter sets. They replace the view selection, HDR buffers and Dolby Vision state in FFmpeg’s order. A failed copy returns at the first error, with the references already acquired or released visible in the destination. Extradata admission also transfers 3D display metadata into AVCodecContext side data.

FFmpeg supplies the AVFrame, AVBuffer, RefStruct, allocator and hardware callback APIs. Surface calls the decoder’s shared SPS, extradata and SEI helpers. Builds configured with `HAVE_THREADS=0` use the initialization, flush and close callbacks. Threaded builds also install the context-copy callback and use the standard library’s byte comparison for view IDs.

From the repository root, set `archive` to the pinned FFmpeg 8.1.1 source tarball, `samples` to the official FATE sample directory and `out` to a build directory.

```sh
python3 ports/ffmpeg/h26x/hevc_threads/build.py stock --archive "$archive" --out "$out"
python3 ports/ffmpeg/h26x/hevc_threads/build.py vive --archive "$archive" --out "$out"
python3 ports/ffmpeg/h26x/hevc_threads/check.py "$out/stock" "$out/vive" "$samples"
make -C "$out/vive" fate-hevc SAMPLES="$samples" THREADS=4 THREAD_TYPE=frame
```

The [callback client](context_client.c) forces real allocation failures during initialization and while copying view IDs, film grain and the RPU buffer. It then retries, checks the shared storage and flushes one decoder while its peer retains the picture. The [command comparisons](check.py) run each input with one, two and four frame workers. They use upstream’s two-second window for the damaged `two_first_slice.mp4` fixture. Repeated stock runs can emit different pixel values in the four frames at the end of the unbounded stream.
