# VVC affine motion prediction

FFmpeg calls `ff_vvc_sb_mv_merge_mode` to derive the control points of a merged motion field, and `ff_vvc_affine_mvp` to predict them before decoding motion-vector differences. Both operate on the same motion tables as the surrounding decoder.

- `geometry.vive` projects a neighboring affine model and derives the six H.266 control-point constructions. The four-parameter model rotates the horizontal gradient. The six-parameter model derives the vertical gradient from a third point. Both share VVC motion-vector rounding and clipping.
- `prediction.vive` searches spatial neighbors in coding order, tries inherited and constructed models, handles temporal and zero-motion candidates, and updates the selected reference lists. The adapter reads codec-owned fields and calls the neighboring availability, temporal prediction and subblock storage procedures.

Build with `python3 build.py vive --archive FFmpeg-8.1.1.tar.gz --out OUT`. Given a stock build from the same pin, `python3 check.py STOCK OUT/vive` compares complete motion and control-point tables and exercises each construction directly. `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` runs the upstream VVC frame references.
