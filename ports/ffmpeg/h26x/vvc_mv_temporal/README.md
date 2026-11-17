# VVC temporal motion prediction

FFmpeg uses collocated motion fields to predict block movement from a different picture. The checked workers replace the temporal and subblock portions of `libavcodec/vvc/mvs.c`.

- `vector.vive` implements AMVR rounding, the signed 18-bit clip, collocated-vector compression, and scaling by picture-order distance. The round and clip component functions can be reused by the spatial, affine and intra-block-copy predictors.
- `temporal.vive` chooses a reference list, searches the aligned bottom-right and center sites, and constructs a subblock field from a neighboring vector. Its return value distinguishes an unavailable site that leaves the destination intact from a long-term-reference mismatch that clears it. The subblock fallback copies both lists from the center site.
- The C adapters borrow FFmpeg's vectors, reference records and picture tables and call its existing field writer. Other motion-prediction families can independently replace that writer and the spatial neighbor lookup.

Build with `python3 build.py {stock,vive} --archive FFmpeg-8.1.1.tar.gz --out OUT`. Compare the registered workers with `python3 check.py OUT/stock OUT/vive`, then run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc`. The direct client writes vectors and selection flags, the side effects on the caller and neighbor cache, and all motion-field cells. A cell with an unavailable list has no motion vector for that list.
