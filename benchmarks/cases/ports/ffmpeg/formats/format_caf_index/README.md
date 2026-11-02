# CAF packet indexing

The recorded ALAC fixture repeats fifteen 19-byte compressed packets followed by one 183-byte packet. Each represents 4,096 frames. The two original input sizes contain 128 and 16,384 packets. This case decodes the original variable-length table and writes the position and timestamp in every 24-byte AVIndexEntry. It checks all written bytes, including untouched fields. The original process timer also opens the CAF stream and creates FFmpeg-owned index storage. [Retained checked procedure](../format_shared/archive/caf_index.vive)
