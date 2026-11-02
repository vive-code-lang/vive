# Live raw FFprobe packet fields

The original standalone process compared a live packet reader against whole-input buffering on 64-KiB and 16-MiB stereo s16le streams. This case visits the original 16,384-byte packet extents and checks every position, PTS and duration for the 1,024-packet file. The process's first-packet latency, resident memory, pipe reads and writer output are separate measurements. [Retained live procedure](../format_shared/archive/probe_raw_chunk.vive)
