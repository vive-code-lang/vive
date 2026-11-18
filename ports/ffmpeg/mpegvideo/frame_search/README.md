# Picture-level motion search in progress

[The Surface source](frames.vive) implements the MPEG P-picture prepass, spatial and temporal seeding, intra/inter decisions, B-picture direct-vector geometry, field and bidirectional mode selection and variance updates. It shares the partition search’s spatial predictor. It calls named host operations for frame state, pixel metrics, and the subordinate search providers.

The four entry points passed checked native export and generated-C object compilation on M5. Integration still needs definitions for the `ff_vive_mf_*` host operations, an FFmpeg registration patch, and native differential tests on M5 and Xeon. The registered encoder continues to use FFmpeg’s own P- and B-picture controllers. Its source initialization and picture setup also remain in C.

The source follows FFmpeg 8.1.1 `libavcodec/motion_est.c`, under LGPL-2.1-or-later.
