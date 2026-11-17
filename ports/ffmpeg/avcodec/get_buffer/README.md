# Default decoder frame buffers

The `get-buffer` provider implements FFmpeg 8.1.1's `avcodec_default_get_buffer2`. Video frames reuse one buffer pool per populated plane. The Surface worker increases the image width until all codec-required row alignments hold together. Audio frames share one pool across their planes. A new set of pools replaces the previous one only after allocation succeeds.

For planar audio with more than eight channels, the worker acquires both arrays of plane pointers before publishing either. A refusal leaves the frame safe to free or retry. The pinned upstream code can leave a positive extended buffer count with a null array, which fails in `av_frame_unref`.

Hardware frames use the configured `AVHWFramesContext`. Surface preserves the coded dimensions on success and failure and reports a fixed-pool allocation refusal once per codec context. Pixel allocation and transfer remain the responsibility of the selected FFmpeg hardware backend.

Compare `check.c` against stock and registered builds with `ports/ffmpeg/avutil/compare_client.py`. It exercises every software pixel descriptor, codec alignments, packed and planar audio, cache reuse, live frames across pool changes and rejected allocations. The optional `extended-refusal` argument checks the corrected cleanup. `hardware.c` exercises a real hardware NV12 upload/download, frame sharing, and fixed and dynamic pool errors on an FFmpeg build with the specified device enabled.
