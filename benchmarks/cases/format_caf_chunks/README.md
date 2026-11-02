# CAF chunk traversal

The historical open/close study generated 0, 64 and 4,096 free chunks alternating between zero and twelve payload bytes before 300 mono PCM samples. The fast case repeats the 64-chunk sequence and the data chunk on a seekable input, checking the declared extent, seek target and audio payload. [Retained chunk planner](../format_shared/archive/caf_chunks.vive)
