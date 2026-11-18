# VVC adaptation parameter sets

The decoder derives adaptive-loop-filter coefficients and prediction scaling matrices from a parsed APS in `adaptation.vive`. It retains the raw luma-mapping parameter set for later picture-level derivation. The FFmpeg adapter supplies the parsed fields, normative scan tables and owned parameter slots.

Build the registered decoder with `python3 build.py vive --archive FFmpeg-8.1.1.tar.gz --out OUT`. From this directory, run `python3 ../check_derived_params.py aps STOCK/stock OUT/vive` to compare complete parameter tables, replacement and allocation failures against the pinned decoder. Run `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` for decoded-picture references.
