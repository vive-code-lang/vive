# VVC motion-field storage

FFmpeg records a motion field for every four-by-four prediction unit. Later motion prediction reads these fields from the current picture or a reference picture. This provider implements the six original storage entry points in `libavcodec/vvc/mvs.c`.

- `grid.vive` fills rectangular regions, builds a field from a motion record, and updates intra flags while preserving the existing vectors.
- `affine.vive` expands two or three control points into subblock motion and computes the per-sample offsets used by prediction refinement with optical flow (PROF). It copies active control points into the coding-block grids.
- `gpm.vive` selects or combines fields across the geometric partition boundary. `tables.vive` also supplies FFmpeg's three public geometric-partition lookup arrays.

The adapter borrows the native frame tables and prediction-unit scratch. Motion-field layouts and fixed-point rounding are shared with the other VVC motion predictors.

Run `python3 build.py stock --archive ARCHIVE --out OUT` and repeat with `vive`. Run `python3 check.py OUT/stock OUT/vive` to compare the picture, DMVR and control-point grids, gradient arrays and PROF flags. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-frame references.
