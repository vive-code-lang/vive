# Merging filter formats

FFmpeg calls the merger for each pair of connected filter pads. The Surface worker intersects sample formats, rates, color properties and channel layouts. For video, it keeps alpha or chroma when both lists support it. For channel layouts, it distinguishes an exact layout from a requested channel count. On a successful merge it rebinds the owners of both lists. It also validates and prints the resulting lists for the graph driver.

Select `--enable-libvive-filter-negotiation`. The original `libavfilter/formats.o` calls six checked roots. The native adapter provides typed access to FFmpeg lists, reference slots, allocation, pixel descriptors and channel-layout operations. The [list constructors](../format_lists) and [graph configuration](../graph_formats) have their own switches.

`check.c` calls the original merger table and compares results, list contents and reference ownership through both the compatibility and merge paths. M5 Max and Xeon Platinum 8573C each matched stock on 2,865 records. Successful checks involving a wildcard can rebind references in FFmpeg 8.1.1, even before a caller requests a merge.
