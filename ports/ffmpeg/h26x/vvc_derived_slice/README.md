# VVC derived slice headers

`slice.vive` binds a coded slice to the picture’s CTB map, checks the adaptive-loop-filter references, and derives prediction, quantization and split parameters. It computes entry points from tile and wavefront boundaries in the borrowed CTB sequence. The slice retains its raw header through FFmpeg’s reference API.

Build the registered decoder with `python3 build.py vive --archive FFmpeg-8.1.1.tar.gz --out OUT`. From this directory, run `python3 ../check_derived_params.py slice STOCK/stock OUT/vive` to compare complete derived headers and their partially initialized state on rejection. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-picture references.
