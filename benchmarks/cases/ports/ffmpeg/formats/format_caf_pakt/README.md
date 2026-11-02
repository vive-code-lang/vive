# CAF packet-table output

The registered ALAC remux writes fifteen one-byte packet lengths for each two-byte length. The checked serializer receives the original 19- and 183-byte sizes and a fixed 4,096-frame duration. FFmpeg allocation, audio copies and the output file remain in the registered mux timer. [Retained serializer](../format_shared/archive/caf_index.vive)
