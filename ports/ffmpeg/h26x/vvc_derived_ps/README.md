# VVC frame parameter sets

`picture.vive` activates the SPS and PPS, retains the picture header, derives picture order and weighted prediction, and binds scaling, luma-mapping and adaptive-filter parameters. It preserves virtual boundaries written before a later boundary fails. Ownership stays with FFmpeg’s RefStruct API.

A first gradual-decoding-refresh picture after end-of-sequence can lack its picture header. FFmpeg 8.1.1 dereferences the missing header while updating recovery. Both the native correction and the checked implementation return invalid data.

Build with `python3 build.py vive --archive FFmpeg-8.1.1.tar.gz --out OUT`. Run `python3 ../check_derived_params.py ps STOCK/stock OUT/vive` to compare retained state, recovery, weights, partial errors and reference release. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-picture references.
