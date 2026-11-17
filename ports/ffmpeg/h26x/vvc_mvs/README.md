# VVC motion-vector candidates

`spatial.vive` locates the seven spatial neighbours and checks coded blocks, wavefront availability, prediction mode and merge-region membership. The original decoder caches the first availability decision for each neighbour. The checked implementation reads and writes the same cache.

`ibc.vive` constructs an intra-block-copy vector from left, top and recent coding units. It removes duplicates according to candidate order, applies the difference at the coded precision, and detects a reference region that crosses a coding-tree boundary. `history.vive` chooses which history entry to refresh or evict. The C adapter writes the chosen native record and emits FFmpeg’s original diagnostic on invalid IBC.

`field.vive` shares motion-record loads, stores, and equality with the regular merge decoder. `field.h` checks the layout of the upstream structure borrowed by those workers. Affine motion, temporal candidates, regular merge prediction and motion-field storage have their own providers in this directory’s siblings.

Run `python3 build.py stock --archive FFMPEG.tar.gz --out OUT` and repeat with `vive`. Then run `python3 check.py OUT/stock OUT/vive` to compare the original decoder’s candidate records, history order, cached neighbours, IBC error codes and grid addresses. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` to check whole decoded frames.
