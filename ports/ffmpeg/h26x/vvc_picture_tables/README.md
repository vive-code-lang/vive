# VVC picture tables

[The Surface storage policy](tables.vive) sizes each picture’s coding-tree, prediction, transform, filter, motion and intra-block-copy buffers. A group has a common geometry and reset policy. Changed geometry releases the old group before allocating its members. Reused geometry clears only the state required by the next picture. [The adapter](adapter.h) binds typed FFmpeg pointers and element sizes to the plan.

The pinned decoder compared a coding-tree unit’s side length with its stored area, so it reallocated three intra-block-copy buffers on every unchanged picture. A colour-to-monochrome transition also lost twelve chroma filter buffers at teardown. On partial resizing it attempted to visit uninitialized coding-unit owners, and shrinking from six units to one could visit five entries beyond the new allocation. Both Surface and the [native control](native-table-ownership.patch) preserve the owner table’s current extent and retire the unused planes.

```sh
python3 ports/ffmpeg/h26x/vvc_picture_tables/build.py stock --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_picture_tables/build.py vive --archive "$archive" --out "$build"
python3 ports/ffmpeg/h26x/vvc_picture_tables/check.py "$build/stock" "$build/vive"
make -C "$build/vive" SAMPLES="$samples" fate-vvc
```

The direct check records storage sizes, zeroing, pools, slice ownership marks, releases and allocation failures across sixteen picture geometries. It separately exercises shape reuse, colour changes and both growing and shrinking under allocation refusal.
