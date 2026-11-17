# AVC CAVLC inter prediction

[inter.vive](inter.vive) reads P and B inter macroblocks with 16×16, 16×8 and 8×16 partitions, four subpartitions, or direct prediction. It consumes the original padded bit-reader view and shares the AVC partition descriptors, [cache geometry](../partition_cache.vive), and Exp-Golomb readers with the other H.264 components. The native adapter lends one physical cache rectangle at a time and calls the shared motion predictors.

CAVLC reads every subpartition reference into local storage before publishing the motion rectangles. If a later reference overflows, the reader cursor advances to that code and the reference cache keeps its earlier contents. The direct predictor can replace subpartition types, so the subsequent reference and motion phases read the resulting types.

To build the original registered decoder and compare state transitions, use a pinned FFmpeg 8.1.1 archive and run from the repository root

```sh
export PYTHONPATH=ports/ffmpeg
O=/tmp/vive-cavlc-inter
python3 -m h26x.avc_cavlc_inter.build stock --out "$O" --archive "$FFMPEG_ARCHIVE" --core "$PWD/core"
python3 -m h26x.avc_cavlc_inter.build vive --out "$O" --archive "$FFMPEG_ARCHIVE" --core "$PWD/core"
python3 -m h26x.avc_cavlc_inter.check "$O/stock" "$O/link"
```

The differential runs the original inter branch from the supplied source tree. It compares the cursor, return status, motion vectors, subtypes, reference indices, transform eligibility and untouched MVD/direct caches. Both implementations use a fixture for their shared direct-prediction callback in this isolated test. Registered decoder runs use the real direct predictor.
