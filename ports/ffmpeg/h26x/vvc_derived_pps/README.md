# VVC derived picture parameter sets

The decoder retains a derived PPS by its parsed syntax object's identity. When the syntax changes, `decode.vive` constructs the replacement and publishes it after all its maps succeed. Allocation and map failure preserve the previous picture parameters.

`geometry.vive` derives picture dimensions, tile boundaries, CTB ownership and tile-local raster addresses. `map.vive` constructs the ordered CTB map and slice offsets for rectangular slices, explicitly divided tiles, raster-scan tiles and subpictures. The decoder reads those arrays directly from its `VVCPPS`. The adapter supplies the CBS fields, FFmpeg allocations and RefStruct references.

Build both variants with `python3 build.py {stock,vive} --archive FFmpeg-8.1.1.tar.gz --out OUT`. Compare the stock and checked builders with `python3 check.py OUT/stock OUT/vive`. The client compares the full retained PPS and all five allocated tables, and injects failures at each allocation. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-picture references.
