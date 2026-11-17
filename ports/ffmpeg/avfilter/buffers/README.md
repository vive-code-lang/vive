# Public frame sources and sinks

The `buffer`, `abuffer`, `buffersink` and `abuffersink` registrations share their AVFrame ownership rules. Surface submits, moves or clones input frames, closes the source, and pulls queued frames or a requested number of audio samples. Peeking leaves the frame available for the next reader. Queue refusal preserves the upstream ownership and error behavior. [Frame transactions](buffers.vive)

Changing a source’s hardware frame reference or side data releases the old allocation and admits the new references through checked procedures. FFmpeg provides its public structs, format negotiation, frame queue and allocation functions. [Parameter transactions](parameters.vive)

Run `python3 ports/ffmpeg/avfilter/buffers/check.py STOCK_BUILD CHECKED_BUILD` to compare public queueing, held frames, peek and fixed-size audio reads, failed allocations and side data on both media types. [Public client](probe.c)
