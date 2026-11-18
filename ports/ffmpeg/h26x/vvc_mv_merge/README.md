# VVC motion-vector candidates

`candidates.vive` builds the H.266 merge list in decoder order. It visits spatial neighbours, tries the colocated block, adds recent history, averages the first pair, and fills remaining entries with zero motion. Geometric partitioning chooses one prediction list from each of two entries. The worker stops at the requested merge index.

`predict.vive` selects motion-vector predictors by decoded picture order count and adjusts their precision. Ordinary and affine prediction share the neighbour search. The workers borrow FFmpeg's native motion grid and history. Each block needs at most six scratch records.

From this directory, run `python3 build.py stock --archive FFmpeg-8.1.1.tar.gz --out OUT` and repeat with `vive` in place of `stock`. Run `python3 check.py OUT/stock OUT/vive` to compare original merge, geometric partitioning, ordinary MVP and affine MVP results. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-frame references.
