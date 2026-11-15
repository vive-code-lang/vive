# Padded RGBA transpose

From the repository root, run `./benchmarks/bench check ffmpeg-transpose-rgba-padded` to check this workload or `./benchmarks/bench run ffmpeg-transpose-rgba-padded` to time it. Maintained shapes: `ffmpeg-transpose-rgba-padded`.

This case takes the four-byte pixel operation and the visible-width-plus-16 source pitch from the FFmpeg transpose study. It reduces the image from 1280×720 to 192×128. The checked source walks the full rectangle in destination-row order. The Clang++ and Rust controls traverse 8×8 tiles on fitted, disjoint inputs and preserve the source program's write prefix on a short view.

The driver checks every output channel against the source coordinate, including the partial output at a mid-column refusal, and measures one complete padded image per call. The input/output working set is about 200 KiB. This separates the compiler's choice of iteration order from the filter graph, frame allocation and the port's hand-written packed tile network. [Source and pitch study](../../../../../../ports/ffmpeg/transpose/experiments/tiles/README.md)
